/*
 * Board check: a program for a Raspberry Pi 4 that needs no kernel. It tests what QEMU cannot,
 * before seL4 runs on the board: the serial line, the timers, and the sandbox's drivers for the
 * random numbers and the clock, which are the same source files as in the image.
 *
 * It repeats its report, so that nothing is lost if the terminal opens late. The green light
 * flashes slowly after each report. If it flashes fast, the program runs but the firmware has
 * not set the serial port up.
 */

#include <stdbool.h>
#include <stdint.h>

#include <agentic/clock.h>
#include <agentic/random.h>

/* "BCM2711 ARM Peripherals". */
#define PERIPHERALS 0xfe000000ul
#define GPIO_MODE(n) (PERIPHERALS + 0x200000 + 4ul * (n))
#define GPIO_SET_HIGH (PERIPHERALS + 0x200020)
#define GPIO_SET_LOW (PERIPHERALS + 0x20002c)
#define AUX_ENABLES (PERIPHERALS + 0x215004)
#define UART1_DATA (PERIPHERALS + 0x215040)
#define UART1_STATUS (PERIPHERALS + 0x215054)
#define UART1_SPEED (PERIPHERALS + 0x215068)
#define TIMER_STATUS (CLOCK_PADDR + 0x00)
#define TIMER_COMPARE_1 (CLOCK_PADDR + 0x10)
#define TIMER_IRQ 97u /* interrupt 1 of the VideoCore, which the GIC sees as 96 + 1 */
#define GIC_PENDING(irq) (0xff841200ul + 4ul * ((irq) / 32))

#define LIGHT (1u << (42 - 32))
#define WORDS 4

static int failures;

static uint32_t read(uint64_t address)
{
    return *(volatile uint32_t *)address;
}

static void write(uint64_t address, uint32_t value)
{
    *(volatile uint32_t *)address = value;
}

static uint64_t ticks(void)
{
    uint64_t count;
    __asm__ volatile("isb\n\tmrs %0, cntpct_el0" : "=r"(count));
    return count;
}

static uint64_t ticks_per_second(void)
{
    uint64_t hertz;
    __asm__ volatile("mrs %0, cntfrq_el0" : "=r"(hertz));
    return hertz;
}

static void wait_ms(uint64_t ms)
{
    /* The real frequency, in case the register is wrong. */
    uint64_t end = ticks() + ms * 54000;
    while (ticks() < end) {
    }
}

/* -- Output ------------------------------------------------------------- */

static void put(char c)
{
    while ((read(UART1_STATUS) & 1u << 5) == 0) {
    }
    write(UART1_DATA, (uint8_t)c);
}

static void print(const char *text)
{
    while (*text != '\0') {
        if (*text == '\n') {
            put('\r');
        }
        put(*text++);
    }
}

static void print_number(uint64_t n, unsigned base, int width)
{
    char digits[20];
    int length = 0;

    do {
        digits[length++] = "0123456789abcdef"[n % base];
        n /= base;
    } while (n != 0 || length < width);
    while (length > 0) {
        put(digits[--length]);
    }
}

static void item(const char *what, bool ok)
{
    print(ok ? "  ok    " : "  FAIL  ");
    print(what);
    failures += ok ? 0 : 1;
}

/* -- The light and the serial port -------------------------------------- */

static void light_init(void)
{
    write(GPIO_MODE(4), (read(GPIO_MODE(4)) & ~(7u << 6)) | 1u << 6);
}

static void flash(int times, uint64_t ms)
{
    for (int i = 0; i < times; i++) {
        write(GPIO_SET_HIGH + 4, LIGHT);
        wait_ms(ms);
        write(GPIO_SET_LOW + 4, LIGHT);
        wait_ms(ms);
    }
}

/* Pins 14 and 15 have function 5, and the port is on. seL4 expects this too. */
static bool serial_is_ready(void)
{
    return (read(GPIO_MODE(1)) >> 12 & 077) == 022 && (read(AUX_ENABLES) & 1) != 0;
}

/* -- Checks ------------------------------------------------------------- */

static void check_processor(void)
{
    uint64_t level, part;

    __asm__ volatile("mrs %0, CurrentEL" : "=r"(level));
    __asm__ volatile("mrs %0, midr_el1" : "=r"(part));
    item("starts at exception level ", level >> 2 == 2);
    print_number(level >> 2, 10, 1);
    print(" (seL4 needs 2)\n");
    item("processor ", (part >> 4 & 0xfff) == 0xd08);
    print_number(part, 16, 8);
    print(" (a Cortex-A72 is 41..d08.)\n");
}

/* The sandbox's clock driver, against the timer that seL4 uses. */
static void check_clock(void)
{
    uint64_t hertz = ticks_per_second(), start, passed;

    item("timer register says ", hertz == 54000000);
    print_number(hertz, 10, 1);
    print(" Hz\n");
    clock_init(CLOCK_PADDR);
    start = ticks();
    do {
        passed = ticks() - start;
    } while (!clock_passed(CLOCK_PADDR) && passed < 3 * 54000000ul);
    item("clock driver's second took ", passed > 53000000 && passed < 55000000);
    print_number(passed / 54, 10, 1);
    print(" microseconds\n");
}

/* The clock domain reads the timer, because QEMU does not connect its interrupt. */
static void check_timer_interrupt(void)
{
    bool pending;

    write(TIMER_STATUS, 1u << 1);
    write(TIMER_COMPARE_1, clock_count(CLOCK_PADDR) + 1000);
    wait_ms(2);
    pending = (read(GIC_PENDING(TIMER_IRQ)) >> TIMER_IRQ % 32 & 1) != 0;
    write(TIMER_STATUS, 1u << 1);
    print(pending ? "  note  the system timer's interrupt arrives\n"
                  : "  note  the system timer's interrupt does not arrive (as in QEMU)\n");
}

static void check_speed(void)
{
    uint64_t control, first, last;

    __asm__ volatile("msr pmccfiltr_el0, %0" : : "r"(1ul << 27)); /* count at EL2 */
    __asm__ volatile("mrs %0, pmcr_el0" : "=r"(control));
    __asm__ volatile("msr pmcr_el0, %0" : : "r"(control | 1u | 1u << 6));
    __asm__ volatile("msr pmcntenset_el0, %0" : : "r"(1ul << 31));
    __asm__ volatile("isb\n\tmrs %0, pmccntr_el0" : "=r"(first));
    wait_ms(100);
    __asm__ volatile("isb\n\tmrs %0, pmccntr_el0" : "=r"(last));
    print("  note  the processor runs at ");
    print_number((last - first) / 100000, 10, 1);
    print(" MHz\n");
}

/* The sandbox's driver for random numbers. */
static void check_random(void)
{
    uint32_t words[WORDS];
    uint64_t start = ticks();
    int count = 0;

    random_init(RANDOM_PADDR);
    while (count < WORDS && random_word(RANDOM_PADDR, &words[count])) {
        count++;
    }
    item("random numbers:", count == WORDS && words[0] != words[1] && words[1] != words[2]);
    for (int i = 0; i < count; i++) {
        put(' ');
        print_number(words[i], 16, 8);
    }
    print(count == WORDS ? "" : " no answer from the device");
    print(", after ");
    print_number((ticks() - start) / 54, 10, 1);
    print(" microseconds\n");
}

void exception(uint64_t syndrome, uint64_t address, uint64_t data);
void exception(uint64_t syndrome, uint64_t address, uint64_t data)
{
    print("\n  FAIL  exception: syndrome ");
    print_number(syndrome, 16, 8);
    print(", at ");
    print_number(address, 16, 8);
    print(", address ");
    print_number(data, 16, 8);
    print("\nboard check: stopped\n");
    for (;;) {
        flash(1, 100);
    }
}

int main(void)
{
    light_init();
#ifdef BOARD_CHECK_QEMU /* it has no firmware to set the port up */
    write(GPIO_MODE(1), 022u << 12);
    write(AUX_ENABLES, 1);
#endif
    while (!serial_is_ready()) {
        flash(1, 100);
    }
    for (;;) {
        failures = 0;
        print("\nboard check: serial line works, speed setting ");
        print_number(read(UART1_SPEED), 10, 1);
        print("\n");
        check_processor();
        check_clock();
        check_timer_interrupt();
        check_speed();
        check_random();
        print(failures == 0 ? "board check: passed\n" : "board check: FAILED\n");
        flash(5, 500);
    }
}

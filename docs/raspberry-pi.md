# The first boot on a Raspberry Pi 4

This starts the project’s seL4 images on a Raspberry Pi 4 Model B, in three steps: a small hardware test without seL4, then the [sandbox image](running-sel4.md#the-sandbox-image), then the same image on [seL4’s verified configuration](running-sel4.md#on-the-verified-configuration). The images are built for 1 GB of memory and also run on larger boards.

**Nobody has tried this on a board yet.** All of the images run in QEMU. What QEMU cannot show is listed [below](#what-this-tests-for-the-first-time).

## What you need

* the board and its USB-C power supply;
* a microSD card and a way to write to it from a computer. All of its contents will be lost;
* a USB serial adapter with **3.3 V** signals and three loose female leads. One with 5 V signals can damage the board.

No screen, keyboard or network is needed.

## 1. Prepare the card

Build the files for the card, with Docker set up as in [Running seL4](running-sel4.md):

```sh
make fetch   # once
SEL4_PLAT=bcm2711 make board-card
```

They are in `workspace/pi4-card/`. The Raspberry Pi’s own firmware is among them, from a pinned release.

1. Format the card as FAT32. On Windows or macOS, [Raspberry Pi Imager](https://www.raspberrypi.com/software/) does this if you choose the operating system “Erase”. Windows itself does not offer FAT32 for cards over 32 GB.
2. Copy every file from the folder to the top level of the card, not into a folder.
3. Eject the card, and put it in the slot under the board.

## 2. Connect the serial adapter

Leave the board’s power off. Pin 1 is at the end of the double row of pins nearest the microSD slot. The even-numbered pins are the row along the edge of the board.

| Adapter | Board |
| --- | --- |
| GND | Pin 6, the third along the edge |
| RXD | Pin 8, the fourth (the board’s output, GPIO 14) |
| TXD | Pin 10, the fifth (the board’s input, GPIO 15) |
| 3.3 V, 5 V or VCC | **Leave it unconnected** |

Adapters differ in the colours of their leads, so go by the labels. If the adapter has a jumper or switch for the voltage, set it to 3.3 V.

## 3. Open the serial line

Plug the adapter into the computer and open its port at **115200 baud**, 8 data bits, no parity, 1 stop bit and no flow control. Save the output to a file.

* **Windows:** Device Manager shows the port under “Ports (COM & LPT)”, such as `COM3`. In [PuTTY](https://www.putty.org/), choose “Serial”, that port and speed 115200. Set flow control to “None” under Connection > Serial, and choose “All session output” and a file under Session > Logging.
* **Linux:** `picocom -b 115200 --logfile pi.log /dev/ttyUSB0`

WSL does not see the port, so use a Windows program.

## 4. Run the hardware test

The card starts this first (`kernel=check.img`). Switch the power on. After a few seconds this should appear, and then repeat:

```text
board check: serial line works, speed setting 270
  ok    starts at exception level 2 (seL4 needs 2)
  ok    processor 410fd083 (a Cortex-A72 is 41..d08.)
  ok    timer register says 54000000 Hz
  ok    clock driver's second took 1000000 microseconds
  note  the system timer's interrupt arrives
  note  the processor runs at 1500 MHz
  ok    random numbers: 5b3f09c1 e2714d06 90ab3c7f 1d08e6f2, after 120 microseconds
board check: passed
```

The numbers will differ, and the random ones have to change each time. The notes are for information.

| What you see | Likely cause |
| --- | --- |
| The report | Go on to the next step, even if a line says `FAIL` for the random numbers or the clock driver. The sandbox image uses neither |
| No text, and the green light flashes on and off once a second | The program runs. Swap the leads on pins 8 and 10, and check GND, the port and the speed |
| Unreadable text | The speed is not 115200, or GND is loose |
| The green light flickers fast without a pause | The firmware did not set the serial port up. Check that `enable_uart=1` is in `config.txt` |
| The green light flashes a number of times, pauses and repeats | The firmware cannot start the program. Count the flashes. [Raspberry Pi’s list](https://www.raspberrypi.com/documentation/computers/configuration.html#led-warning-flash-codes) says what they mean; four short ones mean that `start4.elf` was not found |
| Only the red light | The card was not read. Check that it is FAT32 and that the files are at its top level |

## 5. Run seL4

Switch the power off, move the card to the computer and edit `config.txt`. Put a `#` before `kernel=check.img` and remove it from `#kernel=sandbox.img`. Exactly one `kernel=` line may have no `#`. Then start the board as before, with a new log file.

The boot loader’s lines come first, from `ELF-loader started`. The sandbox’s own begin with `monitor: capabilities held: 0xa3` and `monitor: ready`, and end with `supervisor: done`, a few seconds later. The kernel’s own lines between them, in angle brackets, are expected. The sequence tries what must fail.

Check the log against the expected output:

```sh
python3 scripts/check_run.py workspace/sandbox-bcm2711_build --log pi.log
```

Then do the same with `kernel=verified.img`, and check against `workspace/sandbox-bcm2711-verified_build`. This kernel prints nothing itself.

If the output stops early, keep the log. The last line shows how far it got.

## Next

`revoke.img` and `tool-call.img` are the [benchmarks](../benchmarks/sandbox/README.md#on-the-board).

The agent image is not on the card. It needs a second serial port for its [network connection](proposals/networking.md), and only one is on the pins today. It must also be built without `AGENTIC_TEST_SEED`, which gives it fixed random numbers for QEMU. Never share a card or an image that holds a real key.

## What this tests for the first time

| Part | Tested by |
| --- | --- |
| Starting an image from the firmware alone. seL4’s [instructions for the board](https://docs.sel4.systems/Hardware/Rpi4.html) use U-Boot, which this leaves out | Every image |
| The console on pins 8 and 10, which only the firmware sets up | Every image |
| The driver for random numbers. QEMU has no such device | `check.img` |
| Whether the system timer’s interrupt arrives. QEMU does not connect it, so the [clock domain](spec/sandbox.md#a-limit-on-waiting) reads the timer instead | `check.img` |
| The timer interrupt that takes the processor from a thread that never blocks. The monitor’s [limit on waiting](spec/sandbox.md#waiting-for-a-tool-server) needs it | `sandbox.img`, at `revoke, server silent: status 6` |

The hardware test is in [`experiments/board-check/`](../experiments/board-check/check.c). It compiles the sandbox’s own drivers for the clock and the random numbers.

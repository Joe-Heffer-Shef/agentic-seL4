/*
 * The tool call of P2 on Linux, for the container baselines: a client and a tool that
 * returns at once, over one TCP connection. It does the same work as client.c and
 * tool.c in ../sel4: the tool reads the whole message and answers with a status.
 *
 * Usage: tool_call serve PORT
 *        tool_call call ADDRESS PORT WARM_UP RUNS
 *
 * The client prints a line for each message size: the size, then the nanoseconds of
 * each run. run_containers.py builds and runs it.
 */

#define _GNU_SOURCE
#include <arpa/inet.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

#define LARGE 4096
#define SIZES 2

struct message {
    uint32_t length;
    uint8_t bytes[LARGE];
};

static void fail(const char *what)
{
    perror(what);
    exit(1);
}

/* Returns false if the other end closed before the first byte. */
static int read_all(int fd, void *to, size_t length)
{
    size_t done = 0;

    while (done < length) {
        ssize_t n = read(fd, (uint8_t *)to + done, length - done);
        if (n == 0 && done == 0) {
            return 0;
        }
        if (n <= 0) {
            fail("read");
        }
        done += (size_t)n;
    }
    return 1;
}

static void write_all(int fd, const void *from, size_t length)
{
    size_t done = 0;

    while (done < length) {
        ssize_t n = write(fd, (const uint8_t *)from + done, length - done);
        if (n <= 0) {
            fail("write");
        }
        done += (size_t)n;
    }
}

static void send_at_once(int fd)
{
    int on = 1;
    if (setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &on, sizeof on) != 0) {
        fail("setsockopt");
    }
}

static struct sockaddr_in address(const char *host, const char *port)
{
    struct sockaddr_in a = {.sin_family = AF_INET, .sin_port = htons((uint16_t)atoi(port))};
    if (inet_pton(AF_INET, host, &a.sin_addr) != 1) {
        fail("address");
    }
    return a;
}

static void serve(const char *port)
{
    static struct message m;
    struct sockaddr_in a = address("0.0.0.0", port);
    int listener = socket(AF_INET, SOCK_STREAM, 0);

    if (listener < 0 || bind(listener, (struct sockaddr *)&a, sizeof a) != 0
        || listen(listener, 1) != 0) {
        fail("listen");
    }
    printf("ready\n");
    fflush(stdout);
    int fd = accept(listener, NULL, NULL);
    if (fd < 0) {
        fail("accept");
    }
    send_at_once(fd);
    while (read_all(fd, &m.length, sizeof m.length)) {
        uint32_t status = m.length > LARGE;
        if (status == 0 && m.length > 0) {
            read_all(fd, m.bytes, m.length);
        }
        write_all(fd, &status, sizeof status);
    }
}

static int64_t now(void)
{
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (int64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void call(const char *host, const char *port, int warm_up, int runs)
{
    static struct message m;
    struct sockaddr_in a = address(host, port);
    int64_t *samples[SIZES];
    int fd = socket(AF_INET, SOCK_STREAM, 0);

    if (fd < 0 || connect(fd, (struct sockaddr *)&a, sizeof a) != 0) {
        fail("connect");
    }
    send_at_once(fd);
    memset(m.bytes, 1, sizeof m.bytes);
    for (int s = 0; s < SIZES; s++) {
        samples[s] = calloc((size_t)runs, sizeof *samples[s]);
        if (samples[s] == NULL) {
            fail("calloc");
        }
    }
    for (int i = -warm_up; i < runs; i++) {
        for (int s = 0; s < SIZES; s++) {
            uint32_t status = 1;
            int64_t start = now();
            m.length = s == 0 ? 0 : LARGE;
            write_all(fd, &m, sizeof m.length + m.length);
            if (!read_all(fd, &status, sizeof status) || status != 0) {
                fprintf(stderr, "the tool did not answer\n");
                exit(1);
            }
            int64_t end = now();
            if (i >= 0) {
                samples[s][i] = end - start;
            }
        }
    }
    for (int s = 0; s < SIZES; s++) {
        printf("%d", s == 0 ? 0 : LARGE);
        for (int i = 0; i < runs; i++) {
            printf(" %lld", (long long)samples[s][i]);
        }
        printf("\n");
    }
}

int main(int argc, char **argv)
{
    if (argc == 3 && strcmp(argv[1], "serve") == 0) {
        serve(argv[2]);
    } else if (argc == 6 && strcmp(argv[1], "call") == 0) {
        call(argv[2], argv[3], atoi(argv[4]), atoi(argv[5]));
    } else {
        fprintf(stderr, "usage: tool_call serve PORT | call ADDRESS PORT WARM_UP RUNS\n");
        return 2;
    }
    return 0;
}

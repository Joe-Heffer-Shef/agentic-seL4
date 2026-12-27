# Networking, TLS and the API key inside seL4

**Status: decided on 2026-12-27 for [issue 55](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/55), from the evidence below. Step 1 is built. Steps 2 and 3 are not, and no person has reviewed the choices yet.** The [sandbox specification](../spec/sandbox.md#networked-tools) describes what runs today. This page has the security case and the reasons, and continues [Hosting an LLM agent](agent-hosting.md#3-network-driver-stack-and-tls).

## Decisions

| Question | Decision | Confidence |
| --- | --- | --- |
| [Which domain holds the API key](#who-holds-the-api-key) | `llm-inference`, which also ends the TLS connection to the model’s provider | High |
| [What the network domain is trusted with](#what-a-compromised-part-could-do) | Nothing that is secret, once step 2 is done. It can still stop the traffic, and see how much there is | High |
| [Direct memory access](#direct-memory-access) | Avoid it. IP packets go over the serial line, which needs none | High for QEMU, medium for the board |
| [TCP/IP stack](#third-party-code) | lwIP, in the network domain | High |
| [TLS library](#third-party-code) | Mbed TLS 4.1, behind a small interface so that it can be replaced | Medium |
| [Random numbers and the time](#random-numbers-and-the-time) | Settle in step 2 | |

## Steps

Each step runs in QEMU before the next one starts.

1. **TCP/IP in the network domain (built).** The serial line carries IP packets. The gateway outside still ends TLS, holds the API key and sees every prompt, so **this step does not yet protect them**.
2. **TLS and the API key in `llm-inference`.** The provider is then the only one outside that sees a prompt or the key.
3. **TLS in `web-fetch` and `email`**, with name look-ups and a mail service. The gateway then only passes packets on, and any router can take its place.

## Who holds the API key

The key goes in the request, inside the TLS connection. So whichever domain ends TLS sees both the key and the prompts. There are three places to put that:

| Place | Assessment |
| --- | --- |
| The network domain | It would put the key next to the code that reads every packet from outside. A flaw in the TCP/IP stack would then disclose the key and all prompts |
| **`llm-inference`** | **Chosen.** It sees the prompts anyway. No other domain gains anything |
| A domain of its own, between the two | It would keep the key from a flaw in how `llm-inference` handles its clients. That code only copies at most 4064 bytes, so the gain is small, and the prompts would be exposed to one more domain. Look at it again if `llm-inference` starts to interpret what agents send |

`web-fetch` and `email` end TLS themselves too, in step 3. A flaw found by a hostile web server then stays in `web-fetch`, which has neither the key nor any prompt.

## What a compromised part could do

This is the state after step 2 for `llm-inference`. The first column assumes that an attacker controls the part completely.

| Part | Could learn | Could do | Could not |
| --- | --- | --- | --- |
| The network outside, or the gateway | Which servers are contacted, when, and how many bytes | Delay, drop or repeat packets, or stop everything | Read or change a prompt, an answer or the key, as long as TLS holds |
| Network domain: driver and TCP/IP stack | The same | The same. Also signal the tool servers as often as it likes, and send its own packets anywhere | Read the memory of another domain: it has a serial port, its own memory and one page to each server. It has no key to disclose |
| `llm-inference`, for example through a flaw in the TLS library | The key, every prompt and every answer | Give the agent false answers. Pass the key and the prompts to an accomplice outside | Reach the agent’s memory, private files, or other tools. Receive a prompt from a tainted agent: the monitor has taken away the agent’s capability |
| `web-fetch` or `email` | What agents send through it | Ignore its list of allowed addresses | See the key or a prompt |
| Agent | Its own prompts and answers | Use the model as much as its limits allow, and so spend money | See the key. It is not in any page that the agent has |
| Clock domain | Nothing | Make requests fail early, or never. Stop lost packets from being sent again | Read or change anything |

What this rests on:

* **The network domain is where hostile bytes arrive first**, and its stack is ordinary C code with [known flaws in the past](#third-party-code). The design does not need it to be correct. seL4 keeps it in its own address space, and TLS makes what it carries unreadable.
* **Its device has no direct memory access.** With such a device a compromised driver could tell the card to read all memory, and nothing in this table would hold.
* **The TLS library in `llm-inference` is trusted with the key.** It reads bytes that the attacker outside controls, so it is the most exposed trusted code in the system. Metric P3 has to count it.
* **Traffic analysis is not covered.** The length and the time of each prompt are visible outside.
* **The monitor, the loader and the kernel** are trusted with everything, as before. The key will be in the image file and in the loader’s memory, so an image that has a real key in it must be kept as safe as the key. The tests will use a made-up key.

A compromised network domain could also cooperate with a compromised tool server, which can hide data in the length or the time of its requests. That server could send the data out in any case.

## Direct memory access

A network card with direct memory access can read and write any memory unless there is an IOMMU, and the Raspberry Pi 4 has none ([hardware](performance-hardware.md#limits-on-what-the-figures-can-claim)). The options are:

| Option | Assessment |
| --- | --- |
| **IP over the serial line** (SLIP, RFC 1055) | **Chosen.** The driver exists, needs no new capability, and is the same in QEMU and on the board. At 115200 baud the line carries about 11 KB each second, so 4 KB, the largest prompt, takes about 0.4 s. That is short next to the time that a model takes to answer. The far end can be any computer that passes the packets on |
| An Ethernet chip on the board’s SPI pins, driven without direct memory access | The likely next step if the serial line is too slow or a computer at its far end is unwanted. It needs an extra part, a driver, and tests on the board |
| The board’s own Ethernet, with a trusted driver | The driver would join the trusted code, and every claim about containment would depend on it. QEMU 10.0, which the build container has, cannot test it either: support for it was [proposed in 2026](https://patchew.org/QEMU/20260811143557.7862-1-marcelomanzo@gmail.com/) |
| Another board, with an IOMMU | It would also change the baselines for P2 and lose the work on this board |

## Third-party code

| Library | Where | Licence | Version | Trusted for |
| --- | --- | --- | --- | --- |
| [lwIP](https://github.com/lwip-tcpip/lwip) | Network domain | BSD, 3 clauses | A commit of 2026-12-04, pinned in the [manifest](../../sel4/tutorials-manifest.xml) | Nothing |
| [Mbed TLS](https://github.com/Mbed-TLS/mbedtls) (step 2) | Each TLS server | Apache 2.0, or GPL 2.0 or later | 4.1, with fixes until March 2029 | The API key and every prompt |

Both licences allow use in this project, whose own code is under the MIT licence. The build downloads the sources, and this repository has no copy of them.

**lwIP** was the [earlier proposal](agent-hosting.md#3-network-driver-stack-and-tls), and seL4’s libraries already have support for it. Its last release, 2.2.1, lacks later fixes to the checks on the length of a packet, so the build uses a newer commit. Only IPv4 and TCP are compiled in ([`lwipopts.h`](../../sandbox/network/lwip/lwipopts.h)). The parts with the flaws that were published in 2026, such as [SNMP](https://ubuntu.com/security/notices/USN-8423-1), are left out.

**The TLS library** is a choice between fixes and size:

| | Mbed TLS 4.1 | BearSSL 0.6 |
| --- | --- | --- |
| Protocols | TLS 1.2 and 1.3 | [No TLS 1.3](https://www.bearssl.org/tls13.html) |
| Maintenance | [Security fixes until March 2029](https://github.com/Mbed-TLS/mbedtls/blob/development/BRANCHES.md) | Last release on [14 August 2018](https://bearssl.org/changelog.html) |
| Memory | Allocates, so it gets a fixed pool of its own | Never allocates |
| Size | Larger | Much smaller, which suits P3 |

This code reads hostile bytes next to the key, so a flaw has to be fixed soon after it is found. That decides for Mbed TLS. The older branch, 3.6, gets fixes only until March 2027. The tool will use the library through a small interface of its own, so BearSSL, or a verified library, can take its place. How much code and memory Mbed TLS needs here has not been measured.

## Random numbers and the time

Step 2 has to settle both. What is known so far:

* **Random numbers** protect the keys of each TLS connection. x86-64 processors have an instruction for them that any domain can use. The Raspberry Pi 4 has a generator behind a page of device registers. One small driver domain could own it and write a page of random bytes for each TLS server, as the clock domain signals each server today.
* **The time** decides whether a certificate has expired. The board has no clock that keeps the time without power. A time from the network could be false. The TLS server can also refuse any time before the image was built.

lwIP has no source of random numbers in step 1, so its sequence numbers can be guessed. Someone outside could add data to a connection. Until step 2 the gateway is trusted in any case, and after it TLS detects this.

## What step 1 was tested against

* `make sandbox-agent` runs every task, a late answer, silence and a hijacked agent, as before, over TCP. The far end is [`evaluation/ip_line.py`](../../evaluation/ip_line.py), a small TCP for tests that needs no privileges. One run loses about one packet in seven, and every request still gets its answer.
* All of this passes on x86-64, and on AArch64 with the debug kernel and with the verified configuration.
* In one run that is not in the repository, Linux’s own TCP/IP took the place of the test code, through a TUN device. The agent did BEN-002 and USE-006.
* **An early version ran out of connections.** It closed each one in the usual way, which needs a last packet from the other end. A gateway that never sent it stopped all requests after six. The network domain now resets a connection when it has the answer.

## Not confirmed

* Nothing here has run on a board. Its serial port has room for 32 bytes, so it can lose bytes if the network domain is slow to read them. TCP then sends them again.
* The SPI option is from general knowledge of the board, and no chip or driver was looked at in detail.

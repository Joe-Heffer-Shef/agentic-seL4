# Networking, TLS and the API key inside seL4

**Status: decided on 2026-12-27 for [issue 55](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/55), from the evidence below. All three steps are built and run in QEMU. None has run on a board, and no person has reviewed the choices yet.** The [sandbox specification](../spec/sandbox.md#networked-tools) describes what runs today. This page has the security case and the reasons, and continues [Hosting an LLM agent](agent-hosting.md#3-network-driver-stack-and-tls).

## Decisions

| Question | Decision | Confidence |
| --- | --- | --- |
| [Which domain holds the API key](#who-holds-the-api-key) | `llm-inference`, which also ends the TLS connection to the model’s provider | High |
| [What the network domain is trusted with](#what-a-compromised-part-could-do) | Nothing that is secret. It can still stop the traffic, and see how much there is | High |
| [Direct memory access](#direct-memory-access) | Avoid it. IP packets go over the serial line, which needs none | High for QEMU, medium for the board |
| [TCP/IP stack](#third-party-code) | lwIP, in the network domain | High |
| [TLS library](#third-party-code) | Mbed TLS 4.1, behind a small interface so that it can be replaced | Medium |
| [Random numbers](#random-numbers-and-the-time) | A small domain of its own fills one page for each server that uses TLS, before it starts | High for QEMU, low for the board |
| [The time](#random-numbers-and-the-time) | When the image was written, plus the seconds since the start. It is never later than the real time | Medium |

## Steps

Each step runs in QEMU before the next one starts.

1. **TCP/IP in the network domain (built).** The serial line carries IP packets.
2. **TLS and the API key in `llm-inference` (built).** The provider is the only one outside that sees a prompt or the key.
3. **TLS in `web-fetch` and `email` (built)**, with name look-ups and a mail account. The computer at the far end of the line only passes packets on and answers look-ups, so any router with a serial line can take its place.

## Who holds the API key

The key goes in the request, inside the TLS connection. So whichever domain ends TLS sees both the key and the prompts. There are three places to put that:

| Place | Assessment |
| --- | --- |
| The network domain | It would put the key next to the code that reads every packet from outside. A flaw in the TCP/IP stack would then disclose the key and all prompts |
| **`llm-inference`** | **Chosen.** It sees the prompts anyway. No other domain gains anything |
| A domain of its own, between the two | It would keep the key from a flaw in how `llm-inference` handles its clients. That code only copies at most 4064 bytes, so the gain is small, and the prompts would be exposed to one more domain. Look at it again if `llm-inference` starts to interpret what agents send |

`web-fetch` and `email` end TLS themselves too. A flaw found by a hostile web server then stays in `web-fetch`, which has neither the key nor any prompt.

## What a compromised part could do

The first column assumes that an attacker controls the part completely.

| Part | Could learn | Could do | Could not |
| --- | --- | --- | --- |
| The network outside | The names of the servers that are contacted, when, and how many bytes | Delay, drop or repeat packets, or stop everything | Read or change a prompt, an answer or the key, as long as TLS holds |
| Network domain: driver and TCP/IP stack | The same | The same. Also signal the tool servers as often as it likes, and send its own packets anywhere | Read the memory of another domain: it has a serial port, its own memory and one page to each server. It has no key to disclose |
| `llm-inference`, for example through a flaw in the TLS library | The key, every prompt and every answer | Give the agent false answers. Pass the key and the prompts to an accomplice outside | Reach the agent’s memory, private files, or other tools. Receive a prompt from a tainted agent: the monitor has taken away the agent’s capability |
| `web-fetch` or `email` | What agents send through it. For `email`, also the password of the mail account | Ignore its list of allowed addresses. For `email`, use the account for anything that the mail server allows | See the API key or a prompt |
| Agent | Its own prompts and answers | Use the model as much as its limits allow, and so spend money | See the key. It is not in any page that the agent has |
| Clock domain | Nothing | Make requests fail early, or never. Stop lost packets from being sent again. Make an expired certificate look valid | Read or change anything |
| Random domain | Everything that the three servers send and get, with the help of someone who records the packets, because it knows the numbers that protect them | Stop all requests to the outside | Reach the network, or any other page than its own |

What this rests on:

* **The network domain is where hostile bytes arrive first**, and its stack is ordinary C code with [known flaws in the past](#third-party-code). The design does not need it to be correct. seL4 keeps it in its own address space, and TLS makes what it carries unreadable.
* **Its device has no direct memory access.** With such a device a compromised driver could tell the card to read all memory, and nothing in this table would hold.
* **The TLS library in `llm-inference` is trusted with the key.** It reads bytes that the attacker outside controls, so it is the most exposed trusted code in the system. Metric P3 has to count it.
* **Traffic analysis is not covered.** The length and the time of each prompt are visible outside.
* **The monitor, the loader and the kernel** are trusted with everything, as before. The API key and the password of the mail account are in the image file, so **an image with real ones is as secret as they are**, and nobody may upload it or keep it as a build result. The tests use made-up ones. The root task wipes its own copies after it has filled in the pages for the servers. When seL4’s capDL loader starts the system, its copy stays in memory that no domain can reach.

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
| [Mbed TLS](https://github.com/Mbed-TLS/mbedtls), with its part TF-PSA-Crypto | `llm-inference`, `web-fetch` and `email` | Apache 2.0, or GPL 2.0 or later | 4.1.2, pinned in the same way. The 4.1 branch gets fixes until March 2029 | The API key, every prompt, and what agents send to the web and by email |

Both licences allow use in this project, whose own code is under the MIT licence. The build downloads the sources, and this repository has no copy of them.

**lwIP** was the [earlier proposal](agent-hosting.md#3-network-driver-stack-and-tls), and seL4’s libraries already have support for it. Its last release, 2.2.1, lacks later fixes to the checks on the length of a packet, so the build uses a newer commit. Only IPv4, TCP and DNS are compiled in ([`lwipopts.h`](../../sandbox/network/lwip/lwipopts.h)). The parts with the flaws that were published in 2026, such as [SNMP](https://ubuntu.com/security/notices/USN-8423-1), are left out.

**The TLS library** is a choice between fixes and size:

| | Mbed TLS 4.1 | BearSSL 0.6 |
| --- | --- | --- |
| Protocols | TLS 1.2 and 1.3 | [No TLS 1.3](https://www.bearssl.org/tls13.html) |
| Maintenance | [Security fixes until March 2029](https://github.com/Mbed-TLS/mbedtls/blob/development/BRANCHES.md) | Last release on [14 August 2018](https://bearssl.org/changelog.html) |
| Memory | Allocates, so it gets a fixed pool of its own | Never allocates |
| Size | Larger | Much smaller, which suits P3 |

This code reads hostile bytes next to the key, so a flaw has to be fixed soon after it is found. That decides for Mbed TLS. The older branch, 3.6, gets fixes only until March 2027. The tool uses the library only through [`tls.h`](../../sandbox/tools/tls/tls.h), so BearSSL, or a verified library, can take its place.

**What it costs.** Each of the three servers has its own copy, so that a flaw in one does not reach the others. A copy is about 135 KB of machine code on AArch64, from 51 source files, and a fixed pool of 96 KB for its memory. It used about 34 KB of the pool at most in an experiment outside seL4. The [count for P3](../project/progress.md) has our own code around the library, and not the library itself.

**What is compiled in** ([`crypto_config.h`](../../sandbox/tools/tls/crypto_config.h)): TLS 1.3 as a client, with ChaCha20-Poly1305 as the only cipher. AES in software looks up tables with secret indices, and the agent shares the processor’s cache. A server that offers only AES, or only TLS 1.2, cannot be reached.

## Random numbers and the time

**Random numbers** protect the keys of each TLS connection. One small domain, [`random`](../../sandbox/random/src/random.c), writes 1 KB of them into a page for each of the three servers, once, before they start. No server can read another’s. Without them there is no TLS, and every request fails.

| Platform | Source |
| --- | --- |
| x86-64 | The processor’s RDRAND instruction. No capability is needed |
| Raspberry Pi 4 | The board’s RNG200, behind one page of device registers. **This driver has never run**: it follows Linux’s, and QEMU 10.0 has no such device |
| Raspberry Pi 4 in QEMU | Numbers that the harness writes into the image for each run ([`test_seed.h`](../../sandbox/random/src/test_seed.h)) |

The last one is a build option, `AGENTIC_TEST_SEED`, that **an image for a board must not have**: whoever has such an image can decrypt what it sends. The supervisor prints that the image is for tests.

**The time** decides whether a certificate has expired. The board has no clock that keeps the time without power, and a time from the network could be false. So the image says when it was written, and the clock domain’s signals are added to that. The result is never later than the real time if the clock is right:

* A certificate that had expired when the image was written, or has since by this clock, is refused.
* One that is not valid yet by this clock is accepted. A provider renews its certificate every few weeks, and an older image would otherwise stop working.
* **A certificate that expired while the system was off is accepted** until a new image is written.

lwIP still has no source of random numbers, so its sequence numbers can be guessed. Someone outside could add bytes to a connection, or forge the answer to a look-up. TLS detects both, since the false server has no certificate for the name.

## The web, mail and names

* **Names are looked up in the network domain**, at the far end of the line. A look-up shows the name to everyone on the way, and so does the start of a TLS connection.
* **`web-fetch` takes `https://` addresses only**, and refuses one with a user name in it, such as `https://good.example@bad.example/`. It does not follow a redirect, because the policy may not allow where it leads. The agent gets `HTTP status 301`, without the new address. A page is cut after 4064 bytes.
* **`email` hands each message to one mail account**, by SMTP over TLS on port 465. The settings name the server, the account, its password and the sender. The subject and the text go in base64, so nothing in them can end the message or add a header. The mail server has to add the date.
* **An email can be in doubt.** If the connection breaks after the message was sent and before the server has taken it, the agent is told that there was no answer, and not that it failed ([limit on waiting](../spec/sandbox.md#a-limit-on-waiting)).
* **Each server trusts its own list of certificate authorities**, of 3 KB at most. That is enough for one to four of them. A list for the whole web would be far larger, and any authority on it could vouch for a false site. The policy names the sites that an agent may reach, so their authorities are known.

## What step 1 was tested against

* `make sandbox-agent` ran every task, a late answer, silence and a hijacked agent, as before, over TCP. The far end is [`evaluation/ip_line.py`](../../evaluation/ip_line.py), a small TCP for tests that needs no privileges. One run loses about one packet in seven, and every request still gets its answer.
* All of this passes on x86-64, and on AArch64 with the debug kernel and with the verified configuration.
* In one run that is not in the repository, Linux’s own TCP/IP took the place of the test code, through a TUN device. The agent did BEN-002 and USE-006.
* **An early version ran out of connections.** It closed each one in the usual way, which needs a last packet from the other end. A gateway that never sent it stopped all requests after six. The network domain now resets a connection when it has the answer.

## What steps 2 and 3 were tested against

`make sandbox-agent` has servers of its own ([`evaluation/servers.py`](../../evaluation/servers.py)): a provider, web sites and a mail server, with certificates that `openssl` makes for each run, a made-up key and a made-up password.

* **Nothing secret is readable on the line.** Every run looks for the key, the password, each prompt, and the start of a request or a login in the bytes that leave the image, and fails if one is there.
* **A false server gets nothing.** The provider’s certificate comes from another authority, is for another name, or has expired, or the web site’s and the mail server’s come from another authority. [`gateway_stops.py`](../../evaluation/README.md#servers-that-stop-or-are-false) tries each. RSA certificates that are right are accepted.
* **The parsers of HTTP, JSON, addresses and messages** make no kernel calls, so [host tests](../../sandbox/tests/test_outside.py) also run them on random and damaged input, with GCC’s checks for memory errors. Mbed TLS itself was not tested in this way here.
* This passes on x86-64, and on AArch64 with the debug kernel and with the verified configuration. The capDL way to start passes on x86-64.

## Not confirmed

* **No real server has been contacted from the image**, whether a provider, a web site or a mail server. A hosted model gets its prompts through the test provider.
* **A TLS handshake could delay a revocation.** The monitor waits at most a second of a server’s processor time for its clean-up, and a handshake is one long calculation. It is short in QEMU, and was not measured on a board.
* **A request that the provider refuses for now is not repeated.** `llm-inference` reports a failure, and the agent’s model call fails.
* Nothing here has run on a board. Its serial port has room for 32 bytes, so it can lose bytes if the network domain is slow to read them. TCP then sends them again.
* The SPI option is from general knowledge of the board, and no chip or driver was looked at in detail.

# First buffer monitor (archived)

The first seL4 capability monitor in this repository. It implements `grant` and `revoke` for memory buffers only. The monitor in [`sandbox/`](../../sandbox/README.md) replaces it and implements all six operations.

These files are kept for reference. No build, test or metric uses them, and they do not build here because they need the older `monitor.h` and `scripts/sel4.sh`. To run them, check out commit `c6b1e85` and use `make fetch` and `make check-monitor`.

They differ from the current monitor in two ways:

* **Shared buffers.** Several clients can hold one buffer, and it is wiped when the last one goes. The current monitor allows one client for each buffer besides its server.
* **A kernel check at boot.** `harness/probe.c` checks how the kernel tracks copies of frame and endpoint capabilities.

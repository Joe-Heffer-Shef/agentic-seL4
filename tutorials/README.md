# Tutorial solutions

Each directory here holds your work on one seL4 tutorial: the C sources you edit. They are copied over the generated tutorial in `workspace/<name>/` before every build.

* `make init TUT=<name>` creates `tutorials/<name>/` from the tutorial’s starting state if it does not exist yet.
* Edit the files here, not in `workspace/`, which is disposable.
* `make check TUT=<name>` passes once the program prints the tutorial’s final completion text.
* CI runs the same check for `capabilities` and `ipc` once their directory contains a `.c` or `.h` file. Until then it checks that the unmodified starting code builds and prints the expected starting output. Add other tutorials to the matrix in `.github/workflows/sel4-tutorials.yml`.

Other files, such as notes in Markdown, can sit alongside the sources and are ignored by the build.

| Tutorial | Files to edit | Topics |
| --- | --- | --- |
| `capabilities` | `src/main.c` | CSpace, CNodes, `seL4_CNode_Copy`, `Delete`, `Revoke`, invoking caps |
| `ipc` | the client and server sources | Endpoints, badges via `seL4_CNode_Mint`, `Call`/`ReplyRecv`, message registers, cap transfer |

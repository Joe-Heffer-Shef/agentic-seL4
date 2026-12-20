# Thin wrapper around scripts/sel4.sh. Each target runs inside the seL4 build
# container unless SEL4_NATIVE=1 is set. Example: make check TUT=capabilities

TUT ?= capabilities
SEL4 := scripts/sel4.sh

.PHONY: help shell fetch init solution build simulate check check-start test-solution clean

help:
	@$(SEL4) help
	@echo
	@echo "Make targets: shell fetch init solution build simulate check check-start test-solution clean"
	@echo "Pick a tutorial with TUT=<name> (default: $(TUT))"

shell:
	@$(SEL4) shell

fetch:
	@$(SEL4) fetch

init:
	@$(SEL4) init $(TUT)

solution:
	@$(SEL4) init $(TUT) --solution

build:
	@$(SEL4) build $(TUT)

simulate:
	@$(SEL4) simulate $(TUT)

check:
	@$(SEL4) check $(TUT)

check-start:
	@$(SEL4) check $(TUT) --start

test-solution:
	@$(SEL4) test-solution $(TUT)

clean:
	@$(SEL4) clean

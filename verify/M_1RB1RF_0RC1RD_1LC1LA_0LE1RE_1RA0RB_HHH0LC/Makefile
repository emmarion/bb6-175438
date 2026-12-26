# Builds the proof and prints the statement and its assumptions.   make -j8
# Needs Coq 8.20.1. Any file that fails stops the build with an error and a nonzero exit code.
# Some files may need more than the usual 8 MB of stack: raise the limit for the build, or say that it was not possible.
STACK = ulimit -s 65520 2>/dev/null || echo 'WARNING: the stack limit could not be raised to 64 MB (now:' `ulimit -s` 'kB). If a file ends with "Stack overflow" or a segmentation fault, this is the reason, not the proof.';
BUSYCOQ := ..
ENTRY := ../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC
FOLDERS := e000_399 e400_up other x y
.PHONY: all version clean
all: version Makefile.coq
	+@$(STACK) $(MAKE) --no-print-directory -f Makefile.coq
	@$(STACK) set -x; coqc -q -w none -noglob -Q $(BUSYCOQ) BusyCoq $(FOLDERS:%=-Q % L3) $(ENTRY).v

version:
	@coqc --version | grep -q 'version 8\.20\.1' || { echo 'This proof needs Coq 8.20.1; found:'; coqc --version; exit 1; }

Makefile.coq: _CoqProject
	coq_makefile -f _CoqProject -o Makefile.coq

clean:
	if [ -e Makefile.coq ]; then $(MAKE) -f Makefile.coq cleanall; fi
	rm -f $(ENTRY).vo $(ENTRY).vok $(ENTRY).vos $(ENTRY).glob Makefile.coq Makefile.coq.conf .Makefile.coq.d

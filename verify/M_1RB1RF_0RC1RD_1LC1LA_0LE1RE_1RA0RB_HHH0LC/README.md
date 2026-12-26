# BB(6) holdout #175438 never halts

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25651734.svg)](https://doi.org/10.5281/zenodo.25651734)

This folder contains a Coq proof that the 6-state, 2-symbol Turing machine

    1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC

does not halt when started on the blank tape. It was on the community's list of BB(6) holdouts of 25 December 2026
([465 machines](https://wiki.bbchallenge.org/w/images/a/a3/BB6_holdouts_465.txt)).

It settles one machine. It does not settle BB(6).

**Names.** The text above defines the machine and is its real name. `175438` is the number printed beside it in the community's
[list of 608 holdouts](https://wiki.bbchallenge.org/wiki/Holdouts_lists) of 30 October 2026; newer lists carry no numbers. It is a BB(6) number:
bbchallenge.org numbers five-state machines separately. Inside the proof and our notes the machine is called `L3`, which is why the
Coq library has that name and most files begin with `lin3`.

## The statement

[`M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v), beside this folder, is the file to read. It spells out the machine as a table of twelve entries, the blank tape, one step,
and what halting means (state F reads 0, the only missing entry), and it prints the assumptions of the final theorem:

    Definition tm := TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC".
    Theorem nonhalt : ~ halts tm c0.
    Closed under the global context

## Check it yourself

You need Coq 8.20.1 and GNU make.

    git clone https://github.com/emmarion/bb6-175438
    cd bb6-175438/verify/M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC
    make -j8

The Makefile checks the Coq version and stops with an error if any file fails. At the end it
compiles the statement file, which prints the statement and `Closed under the global context`.

- **Stack:** some files need more than the usual 8 MB of stack. The Makefile raises the limit to 64 MB. If your system does not allow that,
  it prints a warning, and some files will then stop with "Stack overflow" or a segmentation fault.
- **Expected warnings:** Coq says that folders were "previously bound to BusyCoq..." and are "remapped to L3". This is harmless.

| Size and cost | |
|---|---|
| Files | 8,749 here, besides the statement file, and 17 of BusyCoq's |
| Lines | about 753,000 here (745,000 without blank lines and comments), 13,000 in BusyCoq's files |
| Source text | about 55 MB |
| Lemmas and theorems | about 39,700 |
| CPU time | 4.8 hours |
| Elapsed time | 37 minutes with 12 jobs |
| Memory | 5 GB for the largest file; about 22 GB in all with 12 jobs |

The times and memory are from an earlier from-empty build of the same proof, on an Apple Mac Studio. We have built it on macOS only, not on Linux.

## How the proof goes

[SKETCH.md](SKETCH.md) explains the argument. In short: the machine builds stacks of counters on its tape, one deeper
stack after another. Call each round a level. The proof shows that level 18 is reached from the blank tape, and that every level
from 18 on, once reached, leads to the next one in at least one step. A machine that has halted has no next step. There are four kinds of level, by k mod 4.

## What you have to trust

- Coq 8.20.1's kernel, including its virtual machine: `vm_compute` is used widely. `native_compute` is not used.
- That the statement file says what it should. It is short so that you can judge this yourself.

Not done yet:
- Nobody outside this project had checked the proof when it was released.
- It has not been built with Rocq 9.3.1. Coq 8.20 has [known kernel bugs](https://github.com/rocq-prover/rocq/blob/master/dev/doc/critical-bugs.md).
  The proof does not use universe polymorphism, SProp, rewrite rules or primitive projections; it does use nested and mutual fixpoints and,
  through BusyCoq, functors. We hope to port it to Rocq 9.3.1.
  That is more than a rebuild: our notes from the start of the work say that BusyCoq did not build with Rocq 9.1.

Done since the release: on 26 December 2026 we ran `coqchk`, Coq's separate checker for compiled files, on the whole proof and everything it
loads (8,968 libraries, standard library included). It ended with "Modules were successfully checked". After `make`, in this folder:

    ulimit -s 65520
    coqchk -bytecode-compiler yes -o -Q .. BusyCoq -Q e000_399 L3 -Q e400_up L3 -Q other L3 -Q x L3 -Q y L3 \
      BusyCoq.M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC

It took 1 hour 40 minutes and 12 GB. `-bytecode-compiler yes` lets `coqchk` use Coq's virtual machine, so that is still trusted.
The axioms that `-o` lists are those of every library loaded, used or not; `Print Assumptions` shows that the theorem uses none.

## How it was made

AI agents wrote the proof under the direction of Eric Marion, between 20 November and 26 December 2026: Anthropic's Claude
(Opus 5.5, Fable 5.2, Opus 5.6) and OpenAI's Astra (GPT-6.3-Astra in Codex, 16 to 21 December). A Claude Fable 5.2
session led the work of some of the other agents. This README was drafted by Claude too.
The files are long and repetitive in places, and some are loaded without being needed. See [CREDITS.md](CREDITS.md) and [PROVENANCE.md](PROVENANCE.md).

## Related work on this machine

Three public projects studied this machine before this release. We found them in a search on 16 December 2026; no file or theorem of
theirs is used here.
- [esdrasgbedozin/bb6-machine2](https://github.com/esdrasgbedozin/bb6-machine2) (Rocq, since 12 December 2026): non-halting derived from
  four named hypotheses, which its authors state are not proved, and an exact accelerated simulation.
- [fractal-geometry-explorer/busy-beaver-explorer](https://github.com/fractal-geometry-explorer/busy-beaver-explorer): a rule for how the
  tape changes from pass to pass, found by simulation, and a Lean proof of which configuration the run would have to reach in order to halt.
- [google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (Lean, December 2026): the run follows a closed set of tape rules
  (`has_segmented_reduction`). That leaves open whether it halts.

## Licence

MIT, the same as BusyCoq. Copyright (c) 2026 Eric Marion for the files in this folder; see [LICENSE](LICENSE).

## Where things are

This repository is a fork of [ccz181078/busycoq](https://github.com/ccz181078/busycoq) at commit `33209bc7` (2 November 2026, the newest on its `BB6`
branch when the work began on 20 November), with our commits added.
New are this folder, the statement file beside it, `.github/README.md` and `CITATION.cff`; no file of BusyCoq was changed. 17 files of `verify/` are used.

| Folder | Files |
|---|---|
| `e000_399` | `lin3e` with a number below 400 |
| `e400_up` | `lin3e` with a number from 400 up |
| `x`, `y` | names starting `lin3x`, `lin3y` |
| `other` | everything else; the last file of the proof is `other/lin3ybc_final.v` |

All of them have the one Coq library name `L3`; BusyCoq is loaded from the folder above. The layout follows BusyCoq: one file `verify/M_<machine>.v` per
machine, with `HHH` for the halting entry `---`.

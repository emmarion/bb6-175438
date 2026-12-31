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
Coq library has that name and most of its modules begin with `lin3`.

## The statement

[`M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v), beside this folder, is the file to read. It spells out the machine as a table of twelve entries, the blank tape, one step,
and what halting means (state F reads 0, the only missing entry). It states the result in BusyCoq’s usual form.

    Definition tm : TM := TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC"%string.
    Theorem nonhalt : ~ halts tm c0.

## Check it yourself

You need Coq 8.20.1 and GNU make.

    git clone https://github.com/emmarion/bb6-175438
    cd bb6-175438/verify/M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC
    make -j8

The Makefile checks the Coq version and stops with an error if any file fails. At the end it
compiles the statement file. Coq prints the definitions and reports `Closed under the global context` twice.
The first of these final reports covers `nonhalt`. The second also covers the machine table, blank tape,
halting definitions and the theorem that the run reaches a configuration after any number of steps.

- **Stack:** the Makefile raises the stack limit to 64 MB. If your system does not allow that, it prints a warning. This version also built with the usual 8 MB
  on our machine; if a file stops with "Stack overflow" or a segmentation fault, the limit is the reason.
- **Expected warnings:** Coq says that a folder was "previously bound to BusyCoq..." and is "remapped to L3". This is harmless.

| Size and cost | |
|---|---|
| Files | 270 here, besides the statement file, and 17 of BusyCoq's |
| Lines | 42,508 here, about 13,000 in BusyCoq's files |
| Source text | about 2.5 MB |
| Lemmas and theorems | 3,232 |
| CPU time | 136 seconds |
| Elapsed time | 44 seconds with 12 jobs |
| Memory | about 0.5 GB for the largest process and 1.8 GB across the workers |

The times and memory are for a clean build of the proof files on an Apple Mac Studio with Coq 8.20.1 on macOS.
The statement file is checked separately and takes about 0.8 GB. The example above uses eight jobs.

**Version 1.4.0 proves the same theorem with a shorter argument.** The statement file is unchanged.

| Version | Files | Lines |
|---|---|---|
| 1.0.0 | 8,749 | about 753,000 |
| 1.1.0 | 795 | 287,839 |
| 1.2.0 | 399 | 154,155 |
| 1.3.0 | 351 | 91,770 |
| 1.4.0 | 270 | 42,508 |

The first release took 37 minutes to build with 12 jobs.

## How the proof goes

The machine builds a stack of number stores on its tape, turns round and starts a larger stack. Call one round of this a level.
Coq evaluates the run from the blank tape to the start of level 3. General laws of the machine lead from there to a fixed moment
in level 4, the tenth visit to one particular store of the stack.
One theorem, [`lin3ybc_final.next`](proof/lin3ybc_final.v#L17), takes the machine from this moment in any level from 4 on to the same moment in the next level, in at least one step.
So the run passes through infinitely many such moments, and the machine can never halt.

[PROOF.md](PROOF.md) explains the whole argument to a reader who knows Turing machines and nothing about this project.
[SKETCH.md](SKETCH.md) is the reference behind it, with the exact bounds, the special cases and links to the theorems.

## What you have to trust

- Coq 8.20.1's kernel, including its virtual machine: 20 files use it (`vm_compute` or `vm_cast_no_check`). `native_compute` is not used.
- That the statement file says what it should. It is short so that you can judge this yourself.

The proof uses no axiom. One of BusyCoq's files, `LibTactics.v`, declares one (`inj_pair2`), which is loaded but not used: `Print Assumptions` would name it.

**Checks and limitations**

- We do not claim independent external verification.
- It has not been built with Rocq 9.3.1. Coq 8.20 has [known kernel bugs](https://github.com/rocq-prover/rocq/blob/master/dev/doc/critical-bugs.md).
  The proof does not use universe polymorphism, SProp, rewrite rules or primitive projections; it does use nested and mutual fixpoints and,
  through BusyCoq, functors. We hope to port it to Rocq 9.3.1.
  That is more than a rebuild: our notes from the start of the work say that BusyCoq did not build with Rocq 9.1.

Coq's separate checker `coqchk` checked the whole proof of v1.4.0, including the standard
library it loads. It reported "Modules were successfully checked". After `make`, you can repeat the check in this folder.

    ulimit -s 65520
    coqchk -bytecode-compiler yes -o -Q .. BusyCoq -Q proof L3 \
      BusyCoq.M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC

It took 43 seconds and about 0.7 GB. `-bytecode-compiler yes` lets `coqchk` use Coq's virtual machine, so that is still trusted.
The axioms that `-o` lists are those of every library loaded, used or not; `Print Assumptions` shows that the theorem uses none.

## How it was made

Eric Marion directed the work. AI agents from Anthropic (Claude Opus 5.5, Fable 5.2 and Opus 5.6)
and OpenAI (Astra in Codex) wrote the first proof. Claude, Astra and Kimi K3.1 Pro (Moonshot AI) have since shortened it
and reduced the time to check it. The file names reflect stages of development. See [CREDITS.md](CREDITS.md) and [PROVENANCE.md](PROVENANCE.md).

## Related work on this machine

Three public projects studied this machine before the first release. We found them in a search on 16 December 2026; no file or theorem of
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

| Path | What |
|---|---|
| `proof/` | all files of the proof; the last one is `proof/lin3ybc_final.v` |

**Merged files.** A file named `A_to_B.v` holds several former files, from A to B, each as a module of its old name.
For example, [`lin3v11_rear.enter`](proof/v06_to_x47_face.v#L56) leads from the end of one level to the start of the next. To find a particular module, search for `Module NAME.` in `proof/`.

All files in `proof/` have the one Coq library name `L3`; BusyCoq is loaded from the folder above. The layout follows BusyCoq: one file `verify/M_<machine>.v` per
machine, with `HHH` for the halting entry `---`.

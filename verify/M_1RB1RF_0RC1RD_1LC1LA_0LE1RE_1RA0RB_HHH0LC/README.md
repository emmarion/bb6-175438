# BB(6) holdout #175438 never halts

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25651734.svg)](https://doi.org/10.5281/zenodo.25651734)

The file [`M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v), beside this folder, is a Coq proof that the 6-state, 2-symbol Turing machine

    1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC

does not halt when started on the blank tape. It was on the community's list of BB(6) holdouts of 25 December 2026
([465 machines](https://wiki.bbchallenge.org/w/images/a/a3/BB6_holdouts_465.txt)).

It settles one machine. It does not settle BB(6). This folder holds the explanations.

**Names.** The text above defines the machine and is its real name. `175438` is the number printed beside it in the community's
[list of 608 holdouts](https://wiki.bbchallenge.org/wiki/Holdouts_lists) of 30 October 2026; newer lists carry no numbers. It is a BB(6) number:
bbchallenge.org numbers five-state machines separately. Our notes call the machine `L3`.

## The statement

The proof file defines the machine from its text near the top, and ends with the theorem in the usual form of a BusyCoq proof:

    Definition tm := Eval compute in (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
    Theorem nonhalt: ~halts tm c0.

`TM_from_str` reads the machine from its text, `c0` is the start (state A on the blank tape), and `halts` means that the machine reaches
a configuration without a next step. These are BusyCoq's definitions, in [`TM.v`](../TM.v), [`BB62.v`](../BB62.v) and [`Individual62.v`](../Individual62.v).
A last theorem, `nonhalt_of_text`, says the same with the text of the machine in the statement itself.

## Check it yourself

You need Coq 8.20.1 and GNU make.

    git clone https://github.com/emmarion/bb6-175438
    cd bb6-175438/verify
    make Makefile.coq
    make -j8 -f Makefile.coq Individual62.vo ES_v3.vo
    coqc -Q . BusyCoq M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v

The two `make` commands compile the 17 files of BusyCoq that the proof needs; the last command checks the proof. At its end Coq prints
`Closed under the global context` twice: the two theorems rest on no axiom. Before that it prints some times of single tactics and
warnings about a deprecated name; both are harmless.

| Size and cost | |
|---|---|
| Files | 1, and 17 of BusyCoq's |
| Lines | 8,303, and about 13,000 in BusyCoq's files |
| Source text | about 0.6 MB |
| Lemmas and theorems | 696 |
| Time | 22 seconds for the proof in one process, and about 5 seconds for BusyCoq's files with 8 jobs |
| Memory | about 1.0 GB |

Measured on an Apple Mac Studio with Coq 8.20.1 on macOS, with the usual stack limit of 8 MB.

**Version 1.6.0 proves the same theorem with a shorter argument, and in one file**, as most BusyCoq proofs are. Up to version 1.5.0 the proof was a folder of
many files, with a short file for the statement beside it.

| Version | Files | Lines |
|---|---|---|
| 1.0.0 | 8,749 | about 753,000 |
| 1.1.0 | 795 | 287,839 |
| 1.2.0 | 399 | 154,155 |
| 1.3.0 | 351 | 91,770 |
| 1.4.0 | 270 | 42,508 |
| 1.5.0 | 193 | 18,542 |
| 1.6.0 | 1 | 8,303 |

The first release took 37 minutes to build with 12 jobs.

## How the proof goes

The machine builds a stack of number stores on its tape, turns round and starts a larger stack. Call one round of this a level.
The blank tape is the start of level 2: Coq evaluates the run from there to the moment when the first visits of this level are paid for.
One theorem, [`next_level`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L8286), takes the machine from the start of any level to the start of the next one, in at least one step.
So the run passes through the starts of infinitely many levels, and the machine can never halt.

[PROOF.md](PROOF.md) explains the whole argument to a reader who knows Turing machines and nothing about this project.
[SKETCH.md](SKETCH.md) is the reference behind it, with the exact bounds, the special cases and links to the theorems.
The top of the proof file gives the argument in a few lines.

## What you have to trust

- Coq 8.20.1's kernel, including its virtual machine: 7 lines of the proof use it (`vm_compute` or `vm_cast_no_check`). `native_compute` is not used.
- That the theorem says what it should. The two lines above and the definitions of BusyCoq behind them are short enough to judge this yourself.

The proof uses no axiom. One of BusyCoq's files, `LibTactics.v`, declares one (`inj_pair2`), which is loaded but not used: `Print Assumptions` would name it.

**Checks and limitations**

- We do not claim independent external verification.
- It has not been built with Rocq 9.3.1. Coq 8.20 has [known kernel bugs](https://github.com/rocq-prover/rocq/blob/master/dev/doc/critical-bugs.md).
  The proof does not use universe polymorphism, SProp, rewrite rules or primitive projections; through
  BusyCoq it does use functors. We hope to port it to Rocq 9.3.1.
  That is more than a rebuild: our notes from the start of the work say that BusyCoq did not build with Rocq 9.1.

Coq's separate checker `coqchk` checked the whole proof of v1.6.0, including the standard
library it loads. It reported "Modules were successfully checked". After the commands above, you can repeat the check in `verify`.

    coqchk -bytecode-compiler yes -o -Q . BusyCoq \
      BusyCoq.M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC

It took 19 seconds and 0.35 GB. `-bytecode-compiler yes` lets `coqchk` use Coq's virtual machine, so that is still trusted.
The axioms that `-o` lists are those of every library loaded, used or not; `Print Assumptions` shows that the theorem uses none.

## How it was made

[Eric Marion](https://github.com/emmarion) directed the work. AI agents from Anthropic (Claude Opus 5.5, Fable 5.2 and Opus 5.6)
and OpenAI (Astra in Codex) wrote the first proof. Claude, Astra and Kimi K3.1 Pro (Moonshot AI) have since shortened it
and reduced the time to check it. See [CREDITS.md](CREDITS.md) and [PROVENANCE.md](PROVENANCE.md).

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

MIT, the same as BusyCoq. Copyright (c) 2026 Eric Marion for the proof file and the files in this folder; see [LICENSE](LICENSE).

## Where things are

This repository is a fork of [ccz181078/busycoq](https://github.com/ccz181078/busycoq) at commit `7aac055c` (31 December 2026), with two commits on top:
the proof file alone, and our explanations. No file of BusyCoq is changed. Its [list of BB(6) holdouts](../BB6Holdouts.v) therefore still contains this machine.

| Path | What |
|---|---|
| `verify/M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v` | the proof |
| `verify/M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC/` | this folder: README.md, PROOF.md, SKETCH.md, CREDITS.md, PROVENANCE.md and LICENSE |
| `.github/README.md`, `CITATION.cff` | the front page and how to cite |

As in BusyCoq, the file name is `M_` and the machine, with `HHH` for the halting entry `---`.

**Branches.** `BB6` always holds the newest version on a recent BusyCoq. It is replaced at each release, so a clone of it cannot simply be pulled.
The release tags do not change, and the branch `BB6-archive` keeps the whole public history of all versions.

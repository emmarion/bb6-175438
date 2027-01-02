# BB(6) holdout #175438 never halts

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25651734.svg)](https://doi.org/10.5281/zenodo.25651734)

This fork of [BusyCoq](https://github.com/ccz181078/busycoq) adds a Coq 8.20.1 proof, using no axioms, that the 6-state,
2-symbol Turing machine `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC` (number 175438 in the community's
list of 30 October 2026) does not halt from the blank tape.
It settles one BB(6) holdout, not BB(6). AI agents wrote it under the direction of [Eric Marion](https://github.com/emmarion).

**Start here: [README](../verify/M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC/README.md)**, with the statement, how to check it, and what has not been checked yet.

The proof is one file: [`verify/M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v`](../verify/M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v).

BusyCoq's own README is [here](../README.md). New here are the proof file, the folder of the same name (the explanations), this page and `CITATION.cff`.
Everything else is BusyCoq's, unchanged.

The branch `BB6` is replaced at each release, so that it is always the newest version on a recent BusyCoq. The release tags and the branch
[`BB6-archive`](https://github.com/emmarion/bb6-175438/tree/BB6-archive) keep every earlier version.

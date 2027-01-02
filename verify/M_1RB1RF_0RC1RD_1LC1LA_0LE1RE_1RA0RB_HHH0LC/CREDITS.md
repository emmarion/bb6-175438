# Credits

**BusyCoq.** The proof is built on [BusyCoq](https://github.com/meithecatte/busycoq) by Maja Kądziołka, in the version continued by
[ccz181078](https://github.com/ccz181078/busycoq) (MIT licence, see LICENSE). It supplies the definitions of Turing machines, tapes and halting,
and the tactics for running machines.

**LibTactics** is by Arthur Charguéraud (MIT/X11 licence, see LICENSE-LibTactics).

**The BB(6) community** at [bbchallenge.org](https://bbchallenge.org) enumerated the machines and keeps the list of holdouts on which this one stood.

**The proof** was directed by Eric Marion ([@emmarion](https://github.com/emmarion)) and written by AI agents:

| Model | Work | Commits |
|---|---|---|
| Claude Fable 5.2 (Anthropic) | first proof: led much of the work and proved parts of it | 864 |
| Claude Opus 5.5 and 5.6 (Anthropic) | first proof: started the project, proved most levels and the general laws | 1,451 |
| Astra 6.3 (OpenAI) | first proof: the run from the blank tape to level 8, and the first forms of a step for every level | 638 |
| Claude Opus 5.6 (Anthropic) | v1.1.0: shortened the proof and replaced computed parts by general laws | not counted |
| Astra 6.3 (OpenAI) | v1.2.0: shortened the opening and moved the induction to the first recurring contact | not counted |
| Kimi K3.1 Pro (Moonshot AI) | v1.3.0: shared repeated proofs and removed unused ones | 46 |
| Astra 6.3 (OpenAI) | v1.3.0: one argument for different stacks and visits | 364 |
| Claude Opus 5.6 (Anthropic) | v1.4.0: one step from each level to the next, more general laws, PROOF.md | 429 |
| Claude Opus 5.6 (Anthropic) | v1.5.0: one law for each thing that a register, a row or the root does, and files named by topic | 358 |
| Claude Opus 5.6 (Anthropic) | v1.6.0: fewer and more general laws, the blank tape as the start of level 2, the proof as one file | 329 |
| Astra 6.3 (OpenAI) | v1.6.0: one induction for the trail and all rows, and one law for their prices | 272 |

Commits differ greatly in size and do not measure contribution.

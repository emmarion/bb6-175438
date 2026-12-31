# Credits

**BusyCoq.** The proof is built on [BusyCoq](https://github.com/meithecatte/busycoq) by Maja Kądziołka, in the version continued by
[ccz181078](https://github.com/ccz181078/busycoq) (MIT licence, see LICENSE). It supplies the definitions of Turing machines, tapes and halting,
and the tactics for running machines. By the git history of the 17 files used here (`verify/`), they were written by:
- Maja Kądziołka: Compute, Flip, LibTactics (adapted), Permute, Pigeonhole
- ccz181078: ES_v3, Eqb, FastRev, HashTable, Individual62, RWLAcc, RWLAcc62
- both: BB62, Enumerate, Helper, Individual, TM

**LibTactics** is by Arthur Charguéraud (MIT/X11 licence, see LICENSE-LibTactics).

**The BB(6) community** at [bbchallenge.org](https://bbchallenge.org) enumerated the machines and keeps the list of holdouts on which this one stood.

**The first proof.** Directed by Eric Marion. Written by AI agents between 20 November and 26 December 2026. Their work overlapped:

| Model | Active (2026) | Role | Commits to the proof |
|---|---|---|---|
| Claude Fable 5.2 (Anthropic) | 23 November to 26 December | led the work of some of the other agents from 23 November on: its own Fable 5.2 workers until 24 December, Astra from 18 December, the Opus workers of the last stage | 864 |
| Astra, `gpt-6.3-astra` in Codex CLI 0.178.0 (OpenAI) | 16 to 21 December | proved the run from the blank tape through levels 5, 6 and 7 to the entry of level 8, and the first, still conditional, forms of a level step with the level as a variable; its goal was set by Eric Marion, and from 18 December the Fable 5.2 lead gave it direction; it worked independently in between | 638 |
| Claude Opus 5.6 and Claude Opus 5.5 (Anthropic) | Opus 5.5: 20 to 23 November and 24 to 26 December; Opus 5.6: 24 to 26 December | Opus 5.5 started the project, as lead and as workers; in the last stage about 500 Opus subagents proved the levels and the general laws and made most of the commits, and separate Opus 5.6 sessions did the integration and the performance work | 1,451 |

**Who directed whom.** The table simplifies. Eric Marion directed the work throughout; there was never one agent in charge of all the others:
- 20 to 23 November: an Opus 5.5 session led Opus 5.5 subagents.
- From 23 November: a Fable 5.2 session led, at first with Fable 5.2 subagents.
- 16 to 21 December: Astra wrote the proofs. Eric Marion set its goal; from 18 December the Fable session also gave it direction, and between
  those notes it worked on its own, with a few subagents of its own.
- 21 to 24 December: the Fable session with Fable subagents again.
- From 24 December: the Fable session led mostly Opus 5.6 and Opus 5.5 subagents. From 25 December, separate Opus 5.6 sessions for integration
  and for performance worked beside it, with subagents of their own. In the last hours the leading session itself ran on Opus 5.6.

**How we know.** From commit signatures, session logs (which cover every day with commits) and working notes. The signatures alone mislead in three ways:
some commits by Opus 5.5 are signed as Opus 5.6, which is why the two are counted together; Astra's commits are unsigned and are identified by their dates,
its session logs and a tag set when it stopped; and an agent that directs others leaves few commits of its own.

**The numbers above and the next paragraph are about the first release (v1.0.0).** Afterwards separate Claude Opus 5.6 sessions, with subagents, shortened
the proof, replaced computed parts by general laws, merged the files and made the build faster.
Astra 6.3 in Codex and its subagents continued this work in December 2026. They shortened the opening,
unified the arguments for reading rows and moved the induction to the first recurring contact (v1.2.0).
For v1.3.0, Kimi K3.1 Pro (Moonshot AI) first shared repeated proofs and removed unused ones (28 December, 46 commits).
Astra 6.3 then replaced separate arguments for different stacks and visits by common ones (28 to 30 December, 364 commits).
For v1.4.0, Claude Opus 5.6 (Anthropic) stated one step that leads from each level to the next, let the general laws begin at level 3,
proved the laws of the machine in more general forms and wrote PROOF.md (30 and 31 December, 429 commits).

**Where the files of the first release come from**, by the date a file of that name first appeared: about 3,300 of the 8,749 files date from the days when Astra was the
only agent committing to the proof, about 800 are older, and about 4,700 are later. Many of the later ones are copies or shortened versions of
earlier files, and some of Astra's were edited afterwards. The general laws that carry every level from 18 on were proved later, by Claude, using
Astra's machinery.
Neither commits nor files measure contribution: both differ greatly in size, and later work builds on earlier work.

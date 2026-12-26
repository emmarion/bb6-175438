# Sketch: why BB(6) holdout #175438, `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC`, never halts

This is a reading guide to the Coq proof, not a second proof. Where the two differ, the Coq files are right. The files call the machine L3.

## 1. The only way to halt
State F reading 0 is the only undefined entry. F is entered only from A reading 1, one cell to the right. So the machine halts exactly
if it steps from A on a 1 onto a 0. The proof shows that from the blank tape the run passes through an
endless sequence of described configurations, each reached from the one before in at least one step. A run that has halted has no next step.

## 2. What the machine does
This section is description, partly from simulation; the proof uses its own exact tape definitions.

**A counter that walks.** The start cell is position 0. After each number of steps below the machine is in state C on a 1 at position x,
with `00` just left of it and `000` just right. A word over the tokens `0111`, `111` and an extra `0` starts at x + 4.

| step | x | word | Q |
|---|---|---|---|
| 241 | -7 | `111 111 111 0111 111` | -1 |
| 376 | -4 | `111 111 111 0 0111 111` | -2 |
| 529 | -1 | `111 0111 0111 0111 111` | -3 |
| 676 | 2 | `111 0111 0111 0 0111 111` | -4 |
| 757 | 5 | `111 0111 111 111 111` | -5 |

Each round moves the head and the left edge of the word 3 cells right; the right edge moves 4, 4, 4, then 0. Q falls by one. To compute Q,
let i be the number of `0111` and `111` tokens to the right. A `0111` counts (1 - (-2)^(i+1))/3, an extra `0` counts (1 - (-2)^i)/3, and `111` counts 0.
So the word is a down-counter in base -2. Call it a **register**. The pattern lasts until step 1192 (Q = -8); the next such configuration, at step 1330, breaks it.

**Registers leave registers behind.** A register ends by running out or by meeting the remains of an older one. What stays on the tape is a pattern
of gaps, and later registers run into it. Such a leftover, met again and again by the registers below it, is a **row**.

**Levels.** The run builds a stack of rows, turns round, and starts a deeper one. One round of this is a **level**. The numbers involved grow like
powers of 4 whose exponents are themselves about 4^k, so simulation reaches only the first few levels.

## 3. The induction
Two families of configurations are defined for every k:
- `regular k`: reached from the blank tape, and in the shape of the start of level k.
- `lineEntry n z` (with n = k-4, z = k-7): the shape in which a level with k mod 4 = 0 hands over. Five further numbers, bounding the sizes left over, are under an `exists`.

`stepAt k` (file `lin3ex1_levels`) says what level k has to do. Three theorems cover the four residues, each for every k >= 9:

| k mod 4 | name | starts from | ends in | theorem |
|---|---|---|---|---|
| 2 | pinch | `regular k` | `regular (k+1)` | `lin3ze1_level.reg_step10` |
| 3 | fold | `regular k` | `regular (k+1)` | `lin3ze1_level.reg_step10` |
| 0 | child | `regular k` | `lineEntry` for level k+1 | `lin3ybc_final.child_step` |
| 1 | line | that `lineEntry` | `regular (k+1)` | `lin3yb7_step.line_step` |

Each arrow is "one or more machine steps". A step theorem alone does not show that level k ever occurs: it assumes `regular k`, or for the line a
`lineEntry` reached from blank. The induction supplies this: the run reaches `regular 18` from the blank tape (`lin3ybc_from18.entry18`), and
each level's end is the next one's start. `lin3ex1_levels.never_halts` joins a child and its line into one double step and
concludes by BusyCoq's `progress_nonhalt`.

**Why the period is 4.** At the start of a level the head stands between a stack of blocks on its left and, on its right, a long blank gap followed by the
remains of a register. Two parities decide how the level ends. One is the parity of k, which selects one of two forms of the left side (`lin3e96_ind.DthAt`). The other is
the parity of the number of blocks. The blocks are used up in pairs, so one or two are left at the end. For a regular start, one is left exactly when k mod 4 is 3 or 0
(`lin3f02_child.left_one`, where m = k-3). On the tape:
- **pinch**: two blocks are left; **fold**: one is left, in the other form.
- **child**: one is left, in the pinch's form. A new register, the child, then runs in front of an older one that is still suspended (`lin3f02_site.site_child`).
  The next start is therefore irregular: it has one block fewer (`lin3h01_single.irr_less`), and right of the gap stand a frozen register and what the child left.
- **line**: the level with that irregular start. The missing block changes the count from two left to one (`lin3h94_fold.left_line`), and the level ends in the regular shape.

## 4. Why a level always succeeds
A level is taken apart into three questions, answered separately and then composed.
- **The stop**: how does the level's last turn end? `chooseStop` compares one number with five thresholds, giving six cases. Pinch and fold always have a stop with a law (`lin3ze1_level.reg_stop`).
- **The root**: in what state is the lowest row then? For pinch and fold there are two outcomes: the ordinary one, and one that gives the first row above it an extra visit (`lin3ya6_level6.root_classes11`).
- **The rows** above the root: the hard part, described below.

**The numbers of a row.** Level k has rows j = 0, ..., k-5 above the root. A row receives visits from below.
- The row stores a list of numbers, changed by each visit; a **marker** is a position in that list. The **price** after u visits is the number at marker u/2 (rounded down).
- The **toll** is a fixed amount for the row's register size P, (32·4^P - 9P - 20)/3. It is the blank space used up when a visit is paid in full.
- The **date** is the first u at which the price passes a fixed ceiling, a little under 4^P/4, or the **deadline** if that comes first.
- The deadline of row 0 comes from the root's date. The deadline of row j+1 is (d - 9)/4, rounded down, where d is the date of row j (`lin3xs7_true.row_step`). So all these numbers are functions of k and j alone.

**The split.** A row is **tied** if its date equals its deadline. Otherwise it has passed its ceiling, and either the price reaches the toll (paid) or it does not. An unpaid
row is split by its date: odd, 2 mod 4, or 0 mod 4. In the last case it may **carry**, which gives the row above one extra visit and moves that row's deadline by one.
These cases exhaust all rows by definition (`lin3xv6_kind.kindOf`). The work was to show that each has a law with j and k as variables. Laws are easy when
there is room before the deadline: an unpaid row pays its toll one visit later (`next_paid`). Two situations have no such room, and facts about the numbers settle them:
- **An unpaid row one visit short of its deadline.** Row 0 is never one short: its date is at least 5 below its deadline (`lin3xy1_near.two_far`). Rows 1 and 2, if one short, have paid
  (`lin3xy7_far.near_far`). So only rows j >= 3 are left; on the line also k <= 2j+5 (`lin3xy9_far.near_rows`). At its deadline every row is over its ceiling
  even at marker 0 (`lin3xy7_far.zero_over`). The remaining rows have their own laws, including one for a row that also carries (`lin3xz9_law.carry_one`).
- **A tied row above a row that may carry.** If the row below stops early at a date divisible by 4, the tied row has already reached its toll (`lin3xz2_num.tie_pays`).

At the top of the stack the dates are small and known. On the line the last three rows are tied at dates 838, 207 and 49 for every k >= 9 (`lin3xy9_top.top_line`; otherwise see `lin3xw9_top.top_dates`).

**Why the walk up the rows closes.** Each law takes the row from its date to its deadline and leaves it in a described form, with the rows above
either untouched or, after a carry, visited exactly once more. The law for the next row allows for that extra visit. So the same description serves at row j+1, and an
induction over the rows covers the whole stack (`lin3ze1_level.row_state10` gives every row a state, `lin3ze1_cover.rows_cover` composes them).
This describes pinch and fold. The child and the line use the same split with their own laws (`lin3ya4_cover14.step_short` with `lin3ze2_short.short_target`; `lin3yb7_step.law_all`).

## 5. General laws and computation
- **For every level from 9 on, by general laws.** The three step theorems have no upper limit on k, no numerical test left as a
  premise and no axiom.
- **The start, up to the entry of level 18, for this one run.** It uses general tape rules and the concrete numbers of these levels.
  At level 18 the register sizes P already exceed 10^12, and values are of the order of 4^P, so they are never written out in digits. A tape is a list of
  (symbol, count) pairs with counts given by formulas. Comparisons use upper and lower bounds of the form a·2^b, with a proof that each rounding is safe (`lin3w08_pow`).
- **Computation inside Coq** (`vm_compute` or `vm_cast_no_check`) occurs in 834 of the 8,749 theory files, on both sides of that line: for the start, and
  for finite checks inside the general laws. Coq's virtual machine is therefore part of what is trusted.
- **Not part of the proof:** the simulators and Python models used to find laws.

Size: 8,749 theory files, about 753,000 lines and 39,700 lemmas and theorems. Of these files, 5,916 are loaded for the run to
level 18 (shared tape rules included) and 2,833 only for the general laws. Some are loaded without being used. The proof was written by AI agents and is not polished: names are stage numbers, and many
laws are proved more than once. A much shorter proof should be possible.

## 6. Where to start reading
Start with `verify/M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v`. It states the result, `nonhalt`, and spells out the machine, the blank tape and halting
(`HHH` in file names stands for `---`). The proof files are in the folder of the same name beside it.
The proof of `nonhalt` is `lin3ybc_final.never_halts`, which applies `lin3ex1_levels.never_halts` to `entry18` and the three step theorems.

After it, read `x/lin3ex1_levels.v` (the induction), `other/lin3ybc_final.v`, then `x/lin3xv6_kind.v` (the split of a row) and the step theorems.
The subfolders only sort files by name: `e000_399` and `e400_up` (lin3e by number), `x`, `y`, and `other`.
The machine, the blank tape and halting are BusyCoq's own definitions (`TM.v`, `BB62.v`, `Individual62.v`).

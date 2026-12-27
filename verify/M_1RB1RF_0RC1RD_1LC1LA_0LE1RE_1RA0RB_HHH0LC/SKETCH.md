# Sketch: why BB(6) holdout #175438, `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC`, never halts

This is a reading guide to the Coq proof, not a second proof. Where the two differ, the Coq files are right. The files call the machine L3.

Names are written `MODULE.THEOREM`. Each name written this way is a link to its line in the proof. A file named `A_to_B.v` holds several former files,
from A to B, each as a module of its old name; to find any other module, search for `Module NAME.` in `proof/`.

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

**Levels.** The run builds a stack of rows, turns round, and starts a deeper one. One round of this is a **level**. The numbers grow like
4^P, where P itself grows exponentially with the level: for row j of level k (section 4), P is about 245·4^(k+j). At level 6 it is already a million, so simulation reaches only the first few levels.

## 3. The induction
Two families of configurations are defined for every k:
- `regular k`: reached from the blank tape, and in the shape of the start of level k.
- `lineEntry n z` (with n = k-4, z = k-7): the shape in which a level with k mod 4 = 0 hands over (k is the level that ends). Five further numbers, bounding the sizes left over, are under an `exists`.

`stepAt k` ([`lin3ex1_levels`](proof/ex1_to_ya1_cond.v#L201)) says what level k has to do. Three theorems cover the four residues. The child's holds for every k >= 8, the other two for every k >= 9:

| k mod 4 | name | starts from | ends in | theorem |
|---|---|---|---|---|
| 2 | pinch | `regular k` | `regular (k+1)` | [`lin3ze1_level.reg_step10`](proof/xz1_to_zf0_level.v#L234) |
| 3 | fold | `regular k` | `regular (k+1)` | [`lin3ze1_level.reg_step10`](proof/xz1_to_zf0_level.v#L234) |
| 0 | child | `regular k` | `lineEntry` for level k+1 | [`lin3ybc_final.child_step`](proof/lin3ybc_final.v#L17) |
| 1 | line | that `lineEntry` | `regular (k+1)` | [`lin3yb7_step.line_step`](proof/xy9_to_yb7_step.v#L1762) |

Each arrow is "one or more machine steps". A step theorem alone does not show that level k ever occurs: it assumes `regular k`, or for the line a
`lineEntry` reached from blank. The induction supplies this: the run reaches `regular 8` from the blank tape ([`lin3ybc_final.entry8`](proof/lin3ybc_final.v#L15)), level 8 is a child, and
each level's end is the next one's start. [`lin3ybc_final.level_step`](proof/lin3ybc_final.v#L19) puts the three theorems together: `stepAt k` for every k >= 8. [`lin3ex1_levels.never_halts`](proof/ex1_to_ya1_cond.v#L228) joins a child and its line into one double step and
concludes by BusyCoq's `progress_nonhalt`.

**Why the period is 4.** At the start of a level the head stands between a stack of blocks on its left and, on its right, a long blank gap followed by the
remains of a register. Two parities decide how the level ends. One is the parity of k, which selects one of two forms of the left side ([`lin3e96_ind.DthAt`](proof/e74_to_e196_spill.v#L270)). The other is
the parity of the number of blocks. The blocks are used up in pairs, so one or two are left at the end. For a regular start, one is left exactly when k mod 4 is 3 or 0
([`lin3f02_child.left_one`](proof/f02_to_zq_fold.v#L22), where m = k-3). On the tape:
- **pinch**: two blocks are left; **fold**: one is left, in the other form.
- **child**: one is left, in the pinch's form. A new register, the child, then runs in front of an older one that is still suspended ([`lin3f02_site.site_child`](proof/e450_to_xi2_site.v#L718)).
  The next start is therefore irregular: it has one block fewer ([`lin3h01_single.irr_less`](proof/e231_to_x06_open.v#L587)), and right of the gap stand a frozen register and what the child left.
- **line**: the level with that irregular start. The missing block changes the count from two left to one ([`lin3h94_fold.left_line`](proof/h94_to_x28_fser.v#L45)), and the level ends in the regular shape.

## 4. Why a level always succeeds
A level is taken apart into three questions, answered separately and then composed.
- **The stop**: how does the level's last turn end? `chooseStop` compares one number with five thresholds, giving six cases. Pinch and fold always have a stop with a law ([`lin3ze1_level.reg_stop`](proof/xz1_to_zf0_level.v#L228)).
- **The root**: in what state is the lowest row then? For pinch and fold there are two outcomes: the ordinary one, and one that gives the first row above it an extra visit ([`lin3ya6_level6.root_classes11`](proof/xz1_to_zf0_level.v#L172)).
- **The rows** above the root: the hard part, described below.

**The numbers of a row.** Level k has rows j = 0, ..., k-5 above the root. A row receives visits from below.
- The row stores a list of numbers, changed by each visit; a **marker** is a position in that list. The **price** after u visits is the number at marker u/2 (rounded down).
- The **toll** is a fixed amount for the row's register size P, (32·4^P - 9P - 20)/3. It is the blank space used up when a visit is paid in full.
- The **date** is the first u at which the price passes a fixed ceiling, a little under 4^P/4, or the **deadline** if that comes first.
- The deadline of row 0 comes from the root's date. The deadline of row j+1 is (d - 9)/4, rounded down, where d is the date of row j ([`lin3xs7_true.row_step`](proof/xs7_to_xw4_visit.v#L32)). So all these numbers are functions of k and j alone.

**Turns and the root.** A level advances in turns; in each turn the head brings one number to the rows on its right. A charge grows by a constant factor with every turn, and the **last turn** is the
first one at which it has reached its bound, so that another regular turn is no longer guaranteed ([`lin3e699_guard.lastTurn`](proof/e259_to_i38_budget.v#L1247)); what follows is the stop. The **root** is the lowest and smallest of these
rows, the one that every turn meets first. Its date is the first turn at which its price is above its ceiling. A root is called **empty** when this date is even and its price is then still at most about 8·4^P,
below the toll of about 10.7·4^P ([`lin3e670_initial.rootEmpty`](proof/e110_to_h08_path.v#L958)): over the ceiling, but not yet able to pay. The word does not mean that nothing is stored in it. Paid and empty are not the only cases.
This is for regular starts; the line has its own versions.

**The split.** A row is **tied** if its date equals its deadline. Otherwise it has passed its ceiling, and either the price reaches the toll (paid) or it does not. An unpaid
row is split by its date: odd, 2 mod 4, or 0 mod 4. In the last case it may **carry**, which gives the row above one extra visit and moves that row's deadline by one.
These cases exhaust all rows by definition ([`lin3xv6_kind.kindOf`](proof/exv_to_yb1_paid.v#L283)). The work was to show that each has a law with j and k as variables. Laws are easy when
there is room before the deadline: once its price has passed the ceiling, an unpaid row reaches its toll one visit later (`next_paid`). Two situations have no such room, and facts about the numbers settle them:
- **An unpaid row one visit short of its deadline.** Row 0 is never one short: its date is at least 5 below its deadline ([`lin3xy1_near.two_far`](proof/xw1_to_xx7_cover.v#L121)). Rows 1 and 2, if one short, have paid
  ([`lin3xy7_far.near_far`](proof/xy6_to_ya4_cover11.v#L181)). So only rows j >= 3 are left; on the line also k <= 2j+5 ([`lin3xy9_far.near_rows`](proof/lin3xy9_far.v#L217)). At its deadline every row is over its ceiling
  even at marker 0 ([`lin3xy7_far.zero_over`](proof/xy6_to_ya4_cover11.v#L85)). The remaining rows have their own laws, including one for a row that also carries ([`lin3xz9_law.carry_one`](proof/xz1_to_zf0_level.v#L141)).
- **A tied row above a row that may carry.** If the row below stops early at a date divisible by 4, the tied row has already reached its toll ([`lin3xz2_num.tie_pays`](proof/xy4_to_zh5_dates.v#L912)).

At the top of the stack the dates are small and known. For every k >= 9 the last three rows are tied at dates 838, 207 and 49, on the line ([`lin3xy9_top.top_line`](proof/xy9_clock_to_clock.v#L145))
and on the other levels ([`lin3xw3_top.top_values`](proof/x12_to_yb7_date.v#L343)). At level 8 the first three of its four rows have the dates 3369, 838 and 207 ([`lin3xw9_top.dates8`](proof/xw9_eight_to_top.v#L85)).

**Why the walk up the rows closes.** Each law takes the row from its date to its deadline and leaves it in a described form, with the rows above
either untouched or, after a carry, visited exactly once more. The law for the next row allows for that extra visit. So the same description serves at row j+1, and an
induction over the rows covers the whole stack ([`lin3ze1_level.row_state10`](proof/xz1_to_zf0_level.v#L203) gives every row a state, [`lin3ze1_cover.rows_cover`](proof/xy4_to_zh5_dates.v#L1243) composes them).
This describes pinch and fold. The child and the line use the same split with their own laws ([`lin3ya4_cover14.step_short`](proof/ya4_to_ya4_cover14.v#L135) with [`lin3ze2_short.short_target`](proof/ya4_to_ze2_short.v#L755); [`lin3yb7_step.law_all`](proof/xy9_to_yb7_step.v#L1743)).

## 5. General laws and computation
- **For every level from 8 on, by general laws.** The three step theorems have no upper limit on k, no numerical test left as a
  premise and no axiom.
- **Levels 6 and 7, by the same laws with their own numbers.** `reg_step10` itself starts at 9, but the laws these two levels need hold from level 6 on. Level 7 is an
  instance of the general composition [`lin3ze1_level.level_of`](proof/xz1_to_zf0_level.v#L217); only its numbers are new. Level 6 has one row too few for that theorem, so the same parts are composed once more for it, in [`lin3zh9_level`](proof/z01_to_z01_entry8_run.v#L16).
  For both levels it is also proved what happens at the row that the run meets right at the entry, the contact row.
  - Level 6 is a pinch ([`lin3zh9_level.level6`](proof/z01_to_z01_entry8_run.v#L195), from the blank tape to the entry of level 7). It has two rows: one is paid at date 207, before its deadline 209, the other is tied at date 49
    ([`lin3zh5_dates`](proof/xy4_to_zh5_dates.v#L1429)). The root's date is 844 and the root is empty; the last turn is 867 ([`lin3zh4_num`](proof/xy4_to_zh5_dates.v#L1260)). The contact row is met in [`lin3zh8_top`](proof/zh6_to_zh8_top.v#L73).
  - Level 7 is a fold ([`lin3zf0_level.level7`](proof/xz1_to_zf0_level.v#L272)). Its three rows have the dates 840, 207 and 49 ([`lin3zf0_dates`](proof/xy4_to_zh5_dates.v#L981)), and the contact row has a law in [`lin3zf0_contact`](proof/i03_to_zf0_contact.v#L537).
    The result is the entry of level 8 (`lin3zf0_entry.eight_by_general_step`).
- **The start, up to the entry of level 6, for this one run** ([`lin3zh1_entry.entry6`](proof/e319_to_zh1_entry.v#L700)). From the blank tape until late in level 4 the run is evaluated inside Coq by one
  engine ([`lin3zh_engine`](proof/z09_to_z09_at1330.v#L11)). It follows a script that is not trusted: every rule is proved sound for any script ([`lin3zh_engine.runN_ok`](proof/z09_to_z09_at1330.v#L106)), and a rule that does not apply stops the run.
  - Level 4's run, the longest computation, is checked in parts side by side ([`lin3z09_run_a`](proof/lin3z09_run_a.v), [`lin3z09_run_b`](proof/lin3z09_run_b.v), [`lin3z09_run_second`](proof/lin3z09_run_second.v)). The states between them are written down in [`lin3z09_at1330`](proof/z09_to_z09_at1330.v#L165) and
    [`lin3z09_half`](proof/lin3z09_half.v), their numbers by a formula that was found by experiment. Nothing is assumed about it: Coq computes that each part ends in exactly the state where the next one starts.
  - Level 4's part of the script stops after 2,943 entries, before level 4 ends. (An entry applies one proved rule, often worth very many machine steps.) There Coq tests the state ([`lin3z09_run_second.x4e_test`](proof/lin3z09_run_second.v#L12)): its current row is
    exactly the one that the general laws describe. What lies to the right of it is read as a list of intervals between powers of two, with remainders mod 4; with these alone Coq computes that
    the child's way through it ends as level 5 needs it.
  - The rest of level 4 follows by laws: the last part of the row ([`lin3f01_trail.finish_cross`](proof/e477_to_f03_head.v#L238)), the child that starts there ([`lin3f02_last.tail_child`](proof/f02_to_zq_fold.v#L90)), its way through what lies on its right
    ([`lin3zq_fold.odd_fold`](proof/f02_to_zq_fold.v#L415), which carries the computation with intervals over to the actual numbers) and its end, which opens level 5 ([`lin3zq_tail.child_opens`](proof/f02_to_zq_fold.v#L357)). [`lin3zq_rest.state_rear`](proof/lin3zq_rest.v#L136) puts them together.
  - Level 5 uses only two bounds on the room at its right end and its remainder mod 4 ([`lin3zq_rear.rear_ok`](proof/lin3zq_rear.v#L5)), none of its digits.

  After the evaluated run the start uses general tape rules and the concrete numbers of these levels. A tape is a list of (symbol, count) pairs with counts given by formulas;
  values of the order of 4^P are never written out in digits. Comparisons use upper and lower bounds of the form a·2^b, with a proof that each rounding is safe ([`lin3w08_pow`](proof/e39_to_w08_pow.v#L1322)).
- **Computation inside Coq** (`vm_compute` or `vm_cast_no_check`) occurs in the start, and
  for finite checks inside the general laws. Coq's virtual machine is therefore part of what is trusted. The number of files is given below.
- **Axioms:** the proof uses none, as `Print Assumptions` shows. BusyCoq's file of tactics (`LibTactics.v`) declares one, `inj_pair2`; the proof loads that file but does not use the axiom.
- **Not part of the proof:** the simulators and Python models used to find laws.

Size: 795 files with 287,839 lines and 18,166 lemmas and theorems; 175 of the files use `vm_compute` or `vm_cast_no_check`.

The 17 files of the base library, about 13,000 lines, are not counted.

About 8 % of the lines stand in modules (the files before merging) that only the start (levels 1 to 7) loads; most of the rest is loaded by both the start and the general laws.
The proof was written by AI agents. Names are stage numbers, not descriptions. The first release (v1.0.0) had about 753,000 lines in 8,749 files;
unused parts, copies of the same argument and repeated headers have been removed since, the part that is proved for this one run only now ends at the entry of level 6 instead of level 18, and small files were merged. The final theorems are the same.

## 6. Where to start reading
1. `verify/M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v`, beside this folder (`HHH` in file names stands for `---`): the machine as a table of twelve entries, the blank tape, what halting means,
   the result `nonhalt`, and what it rests on. Its proof is [`lin3ybc_final.never_halts`](proof/lin3ybc_final.v#L26).
2. [`lin3ybc_final`](proof/lin3ybc_final.v) (file `proof/lin3ybc_final.v`): the end of the proof on one page. `never_halts` applies [`lin3ex1_levels.never_halts`](proof/ex1_to_ya1_cond.v#L228) to `entry8` and `level_step`.
3. [`lin3ex1_levels`](proof/ex1_to_ya1_cond.v#L201) (in the file `proof/ex1_to_ya1_cond.v`): what a level step is, and the induction.
4. [`lin3xv6_kind`](proof/exv_to_yb1_paid.v#L264) (in the file `proof/exv_to_yb1_paid.v`): the split of a row. Then the step theorems in the table of section 3.

The machine type, the step relation and halting are BusyCoq's own definitions (`TM.v`, `BB62.v`, `Individual62.v` in `verify`).

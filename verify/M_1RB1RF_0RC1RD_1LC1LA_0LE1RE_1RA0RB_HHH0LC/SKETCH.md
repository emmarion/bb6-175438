# Reference for the proof that `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC` never halts

[PROOF.md](PROOF.md) explains the argument in a few pages: registers, the laws, rows, the levels and the step from one level to the next. Read it first.
This text is the reference behind it: the names of the theorems, the exact bounds, the special cases and the run at the start.
Neither text is a second proof. Where they differ from the Coq files, the Coq files are right. The machine is BB(6) holdout #175438; the files call it L3.

The names in this text link to the corresponding Coq declarations.
A file named `A_to_B.v` groups a sequence of modules. To locate another module, look for `Module NAME.` in `proof/`.

## 1. Words that are used in two ways
- **Price.** In PROOF.md it is the value of a register less its gap. In this text and in most files the price of a visit is the number x at the last place of a row, or the number of blanks that a visit uses up.
  A gap **pays** if it is long enough, and **credit** is what it holds for later visits.
- **Marker.** In PROOF.md it is a group of six 1s. Section 4 also calls a position in the list of a row's numbers a marker, because the number there is the gap behind the marker.
- **Value.** In PROOF.md the head digit 0 adds 4^(q+1). The table of contacts ([`lin3e126_read.reads`](proof/e126_to_e402_gate.v#L24)) lets the head digit 1 take off the same amount instead. [`one_fall.bank`](proof/one_fall.v#L22) counts as PROOF.md does.
- **Size.** The size P of a row or suffix is a number of base-4 digits, not of cells: its gaps are of the order of 4^P. The **height** of a register is its number of base-4 digits, two tokens each.
- L(n) = 1 + 4 + ... + 4^n is `Lp n` or `LpN n` in Coq, and p of level k is [`lin3e35_kap.P0K`](proof/lin3e35_kap.v#L176) k. The width of the row of blocks is [`lin3e35_kap.PK`](proof/lin3e35_kap.v#L180) k = 2p+2.

## 2. The forms in Coq
**Tape width.** Every step moves a cell from one side of the head to the other. For any run, we can choose cuts at the start and end that remove the same total number of cells and leave the same two infinite tails ([`lin3e107_cons.common_tails`](proof/lin3e107_cons.v#L16)). This gives one width calculation for every stack ([`lin3b1_jump.conserve_CHr`](proof/lin3b1_jump.v#L33)).

**One law of falling.** At each size a dying register leaves the same kind of pair on its left and is fresh again, one size smaller, down to size 0, or 1 for the kind KV. One theorem says this for all three kinds ([`lin3e12_fall.dies`](proof/e12_to_e12_place.v#L102)).
On the way back the head turns the pairs into the gaps of a train and stops in front of them ([`lin3e12_fall.result_dies`](proof/e12_to_e12_place.v#L146)). The end word tells which tail the register had ([`lin3e12_fall.endW`](proof/e12_to_e12_place.v#L81)).
The word of a stopped register is a register one size smaller, at its first index ([`lin3e136_frz.left_word`](proof/e136_to_e608_balance.v#L224)). When it is woken, it takes one round and dies by the same theorem ([`lin3e51_blife.first_life`](proof/e17_to_e54_endl.v#L64)).
A train is written `train w q g r`: q markers, the end w (`Long` is `1^12 0 11`, `Short` is `1^6 0 1^7`, `Wide` is `1^3 0 1^6`), g blanks and the rest r ([`lin3d25_train.train`](proof/d18_to_d26_hand.v#L76)). `openTrain` w q is the train of q+1 markers without its first one; the head stands there after a death.

## 3. The induction
**Words.**
- Level k has k−4 rows above the root. Behind them comes the contact row, which began when a register touched what stood there, a **contact**.
- A visit to the root is a **turn**. From its visit 13 on, a row passes every fourth visit on to the next row, its child. This is a **call**.
- The **deadline** of a row is the date it will reach in this level: the number of calls of the row below, and for the root its last turn. The **ceiling** of the price is
  (4^P - 12P - 16)/4 ([`lin3e41_tow.dM`](proof/e39_to_w48_pow.v#L118)). At the dates of the calls, which are divisible by 4, the price may be higher: a call goes through as long as 15A ≤ 352·4^P, where A = 12P + 16 + 4·price is the **charge**. The **cut** of a row is the first date at which the price is over the bound of its date, or the deadline if that comes first. After the cut a row still gets its visits up to the deadline, but it makes no call any more. The first date at which the root is over its ceiling is its **first unpaid date**; the cut of the root is this date, or the next one if the root can call at it ([`lin3e653_start.root_stop`](proof/exv_to_exv_dates.v#L94)). In Coq the cut is `stopAt`; comments in the proof files say that the row stops there, or call it the date of the row.
- A register **reads** a row when it walks over it for good: it uses up the gaps one after the other and stands behind the row, taller than before.

**The tenth visit.** PROOF.md shows the tape of level 5 at this moment. The register is back in front of the root, with the head at its left end.
A number r is stored as a marker and a gap c - 3r, where c is fixed by the size of the row ([`lin3e11_inv.gapsOf`](proof/d0_to_e18_cycle.v#L164)): c = 32·4^P - 9P - 8. At date u a row holds ⌊u/2⌋ numbers, and the slot behind them is filled exactly when u is even.

**What the condition says.** [`lin3ybc_final.at_level`](proof/lin3ybc_final.v#L16) d c says that the machine c is at this moment of level k = d+4 ([`lin3e623_top.tenth`](proof/e573_to_e601_four.v#L166)), and nothing about how it got there:
- Everything from the old stacks to the last row before the contact row is fixed by k ([`lin3e623_top.stackAt`](proof/e573_to_e601_four.v#L159)). One flag enters, whether the level is a line (d mod 4 = 1): the root of a line begins one block later.
- The five numbers of the contact row and its two open gaps lie within bounds ([`lin3i13_top.holdAt`](proof/e724_to_xv5_poly.v#L193)).
- The suffix is a train or a frozen register with one of two endings ([`lin3e626_kind.suffix`](proof/e242_to_f44_endv.v#L19)), and its size lies in a range fixed by k: from 7T less 7·P0K up to 8T, where T is the size of the contact row ([`lin3f49_tail.behindRow`](proof/e623_to_w03_size.v#L123), [`lin3f49_tail.tailWidth`](proof/e623_to_w03_size.v#L124)).

**The step.**
- **Theorem [`lin3ybc_final.next`](proof/lin3ybc_final.v#L17).** From `at_level d c` the machine reaches, in at least one step, some c' with `at_level (d+1) c'`.
- **Start.** Coq checks the run from the blank tape to the start of level 3 ([`lin3z08_st.blank_start3`](proof/lin3z08_st.v#L18)). The laws of the machine take it from there through level 3 to `at_level 0`, the tenth visit in level 4 ([`lin3zl3_root.level4_ten`](proof/zl3_start_to_rear.v#L172)).
- **Conclusion.** BusyCoq's `progress_nonhalt` turns the endless sequence of these states into [`lin3ybc_final.never_halts`](proof/lin3ybc_final.v#L31).

**From one tenth visit to the next.** Number the rows of a level as a table: entry 0 is the root, and the last entry is the contact row. First the level is finished.
1. *Dates.* The cut C of the root fixes the cuts and deadlines of all rows above it ([`lin3xw7_top.calendar`](proof/exv_to_exv_dates.v#L124)). At level 5, C = 209. The next row then has deadline 50 and cut 49, and the contact row has deadline 10.
2. *Size.* C comes no later than the last turn, which is 214 at level 5, and the register that will come back has a size between fixed multiples of T ([`lin3xw9_base.root_dates`](proof/exv_to_exv_dates.v#L17), [`lin3yb1_own.route_room`](proof/x32_to_yb1_grow5.v#L36)).
3. *Rows.* This is the heart: one induction over the table, from the contact row down to the root ([`lin3xz1_pass.tower`](proof/xy2_to_xz1_pass.v#L567)). The hypothesis for entry i ([`lin3xz1_pass.served`](proof/xy2_to_xz1_pass.v#L518)) says what happens from the tenth visit on:
   - The rows from entry i up take all their visits until entry i has reached its deadline.
   - The tape they leave is written out. The contact row and all behind it are unchanged.
   - A register that comes from below reads entry i and the rows above it, up to but not including the contact row. It grows by at most m(P+4) − 10(T+4), where m is the deadline of entry i and P its size.

   In the step, the calls of entry i are the visits to entry i+1, where the hypothesis holds. Entry i itself can be read for this reason: each number stands as a gap of 4^P to 64·4^P cells with remainder 3 on division by 4. A register gets over such a gap, is one digit taller (at the first gap perhaps not), and is again in the same kind of state ([`lin3f27_link.marks_read`](proof/e556_to_i44_tape.v#L220)). Only what stands behind the numbers needs a choice: the row keeps it from its cut, or replaces it at the next visit ([`lin3xy2_rows.choose`](proof/xy2_to_xz1_pass.v#L382)).
   The induction starts at the contact row. It has reached its deadline, 10.
4. *Stop.* At the last turn, or one visit later, the root can be read ([`lin3ya5_stops.last_visit`](proof/v20_to_ya5_stops.v#L660)).
5. *Way back.* The blocks still left on the left decide how the register comes back ([`lin3xs4_stop.route_of`](proof/e768_to_ya5_kstop.v#L100)).
6. *Return.* The register reads the root, the rows and the contact row and stands in front of the suffix ([`lin3root_stop.over_contact`](proof/xv5_to_yb1_mroot.v#L34), [`lin3ze1_cover.level_contact`](proof/xz1_to_ze1_level.v#L17)).
7. *End.* It walks over the suffix too and leaves a new one, then stops or dies on the blank tape ([`lin3e136_fs.blank_end`](proof/e52_to_e52_e2.v#L57)). The head runs back to the left end of the used tape, and one more register comes from there and dies in the gap ([`lin3v11_rear.enter`](proof/v06_to_x47_face.v#L56)). On a child this is the parent, which has come earlier and waited ([`lin3xy6_step.child_end`](proof/xy6_size_to_step.v#L47)).

Now the next level starts, with new blocks on the left. The rows are gone, and the head stands as in the real tape of PROOF.md:

```
start of a line:     old stacks  blocks  runs of 1s  [1] 0^8 1^6 0 1^7  gap  frozen register  gap  suffix
start of any other:  old stacks  blocks  runs of 1s  [1] 0^8 1^6 0 1^7  gap  suffix
```
8. *Start.* The size of the suffix lies in a window fixed by the level, and the gap in front of it pays for every visit up to the contact ([`lin3zh0_arrive.entrance`](proof/e623_to_w03_size.v#L42), on a line [`lin3v19_floor.lineStart`](proof/ex1_to_ya1_cond.v#L67)). Later sections call this tape the **opening** of the level, irregular on a line and regular otherwise.
9. *First register.* A register comes to the root, with a number between 4^(e−2) and 80·4^e, where e is fixed by the level. From here on one description fits both starts, with the flag of a line in it ([`lin3h13_start.registerAt`](proof/e235_to_x75_room.v#L93), reached by [`lin3e607_seed.first_register`](proof/e602_to_zl4_start.v#L82) and [`lin3x06_line.first_register`](proof/ex6u_to_xz5_up.v#L17)).
10. *Descent.* The rows are made in the gap. Each takes its first visits and opens the next. Then registers touch the suffix twice, and each time it grows. At the first contact the contact row begins, at the second the new row behind it ([`lin3f49_tail.history`](proof/e623_to_w03_size.v#L129)). Seven more visits lead to the tenth ([`lin3e623_top.ten_visits`](proof/e573_to_e601_four.v#L319)).

**The four kinds of level.** The step has four cases, by d mod 4. They differ in the blocks left at the end and in the form of the old stacks.

| d mod 4 | first levels | kind | what happens | next level | theorem |
|---|---|---|---|---|---|
| 1 | 5, 9 | line | the register reads all rows and the suffix and ends on the blank tape | pinch | [`lin3ze1_cover.level_step`](proof/xz1_to_ze1_level.v#L33) |
| 2 | 6, 10 | pinch | the same, with no block missing at the start | fold | [`lin3ze1_cover.level_step`](proof/xz1_to_ze1_level.v#L33) |
| 3 | 7, 11 | fold | the same, with the other form of the old stacks | child | [`lin3ze1_cover.level_step`](proof/xz1_to_ze1_level.v#L33) |
| 0 | 4, 8, 12 | child | a frozen register, the child, is woken and does this; then the register that woke it, its parent, dies | line | [`lin3ya4_cover14.step_child`](proof/xz1_to_ze1_level.v#L47) |

The first three cases are one theorem. They reach the same event, the register between the contact row and the suffix ([`lin3v11_rear.rear`](proof/v06_to_x47_face.v#L50)). Level 5 is no exception: it takes the same bounds as the later levels.

**Why the period is 4.** Two parities decide how the level ends. One is the parity of k, which selects one of two forms of the old stacks ([`lin3e96_ind.DthAt`](proof/e74_to_e96_ind.v#L108)). The other is
the parity of the number of blocks. Put m = k−3 and Lp(m) = 1+4+⋯+4^m. A level starts with
92·Lp(m)+27−⌊m/2⌋ blocks, one for every gap that fits on the strip ([`lin3e137_cnt.cnt_half`](proof/e137_to_e293_walk.v#L26), [`lin3e78_old.fits_iff`](proof/e21_to_e196_balance.v#L94)), and a line with one fewer. This gives 487 at level 4 and 1,957 at level 5. The blocks are used up in pairs, so one or two are left at the end. If none is missing at the start, one is left exactly
when k mod 4 is 3 or 0 ([`lin3i05_law.left_count`](proof/e122_to_i44_rear.v#L233)).
- **pinch**: two blocks are left; **fold**: one is left, in the other form.
- **child**: one is left, in the pinch's form. The last register then freezes near the left end of the tape, in front of the root ([`lin3xt6_route.open_child`](proof/lin3xt6_route.v#L69)). A new one comes from the left end and wakes it. The woken one is the child, and it runs first.
  The next level therefore starts with one block fewer ([`lin3e137_cnt.irr_less`](proof/e137_to_e293_walk.v#L37)): it is a line.
- **line**: the missing block changes the count from two left to one ([`lin3i05_law.left_count`](proof/e122_to_i44_rear.v#L233)), and the next level starts with none missing.

**Where the general step starts.** Level k has k−4 rows between its root and its contact row, so level 4 has none, level 5 one and level 6 two. From the tenth visit in level 4 on, every level uses the general step.
Level 3 comes before it: there the root itself is the contact row, and its tenth visit is already its last turn. It uses the laws of a row, but not the step.
Level 2 cannot be done by these laws at all: its root has no paid turn, not even at date 0. The computed run therefore ends at the start of level 3. Section 5 gives the opening argument.

## 4. Why a level always succeeds
A level is taken apart into three questions, answered separately and then composed.
- **The stop.** A turn is two equal halves, and each half tries the same three contacts: cross, cross, merge. **The register stops at the first contact that is refused, so a stop is one of three contacts in one of two halves** ([`lin3e787_stop.stopAt`](proof/e20_to_xh4_ser.v#L26), [`lin3e787_stop.turn_cases`](proof/e20_to_xh4_ser.v#L38); table in the paragraph "The two halves of a turn"). A merge counts as made when it is full; it need not be paid. If no contact is refused, the turn is an ordinary one, and the stop is the opening crossing at the date q+1. So every level from 4 on has a final visit ([`lin3ya5_stops.last_visit`](proof/v20_to_ya5_stops.v#L660)), from either origin. One theorem moves the tape to the refused contact of a half ([`lin3e787_after.run_half`](proof/e450_to_xw2_fold.v#L53)). For the second half the full merge before it exposes the returned slot, paid or not ([`lin3e221_full.ample_guard`](proof/e121_to_e202_path.v#L145)). If the next crossing succeeds, it reaches a second placement with the same saved gap. The second half in [`lin3e787_after.run_after_first`](proof/e450_to_xw2_fold.v#L68) and the full ascent ([`lin3e610_place.shift_return_word`](proof/e488_to_e607_rise.v#L78)) share this path ([`lin3e369_cycle.through_slots`](proof/e227_to_e373_lift.v#L198)).
- **The root.** At its cut, the root either keeps its slot or makes one more placement. The same rule covers lines, pinches, folds and children, with the head digit and margin as parameters ([`lin3root_stop.over_contact`](proof/xv5_to_yb1_mroot.v#L34)). Below the toll, this placement is the turn of an unpaid ordinary row (paragraph "The root as an ordinary row").
- **The rows** above the root: the hard part, described below.

**The numbers of a row.** Level k has rows j = 0, ..., k-5 above the root. A row receives visits from below.
- The row stores a list of numbers, changed by each visit; a **marker** is a position in that list. The **price** after u visits is the number at marker u/2 (rounded down).
- The **toll** is a fixed amount for the row's register size P, (32·4^P - 9P - 20)/3. It is the blank space used up when a visit is paid in full.
- The root gives row 0 its deadline. If row j has the cut d, row j+1 receives one visit per complete block of four after date 9. Its deadline is ⌊(d−9)/4⌋. The proof uses this recurrence from the first row on ([`lin3e653_start.dueAt`](proof/exv_to_exv_dates.v#L54), [`lin3e653_start.stopAt`](proof/exv_to_exv_dates.v#L55)). The level k and row index j determine all these numbers.

After h visits the row has made exactly ⌊h/2⌋ writes. Its first slot is occupied
at even dates and empty at odd dates. This gives the entire list after the next
visit ([`lin3e569_track.onLedger`](proof/e540_to_e559_prefix.v#L22)). At an even date h a paid reset consumes the
last write and leaves ⌊h/2⌋ entries with both slots empty. The caller accepts the
actual payment v. Of v+2 cells, the contact consumes two and the remaining v
form the gap ([`lin3e570_lift.reset_slots`](proof/e270_to_e615_leaf.v#L249), [`lin3e583_four.short_slots`](proof/e270_to_e615_leaf.v#L590)).

**The low digits of a price.** Count depth i from zero at the root. Row j above it has depth j+1.
Write P for the register size at this depth. It becomes 4P+8 at the next depth.
The proof keeps one small signed integer c for the low digits of the price ([`lin3e39_inst.cT`](proof/e39_to_w48_pow.v#L56)).
On moving up one row it becomes 10c+18P+17. To see why, write L(n) = 1+4+⋯+4ⁿ.
The child terms 2L(2P+4)−8L(2P+3) give exactly 2. The remaining large term, −64·4^P, vanishes in every window used here ([`lin3e39_sz.CON_PL`](proof/e38_to_e239_charge.v#L96), [`lin3e39_inst.res_tower`](proof/e39_to_w48_pow.v#L61)).

At depth i the landing target is exactly −c−3P−9 ([`lin3e267_law.target_exact`](proof/e39_to_w48_pow.v#L162)).
An entry stores what the row laws read: size, digits h, class c, factor and offset ([`lin3e41_tow.ldat`](proof/e39_to_w48_pow.v#L113)).
[`lin3e41_tow.mkLd`](proof/e39_to_w48_pow.v#L115) gives the entry at level k and depth i.
At depth i it uses h = k+2i+5 and reads c modulo 4^(h+1), with the same formula at the root.
The same induction gives 3h+4 ≤ P and 4T+20 < 4^h for its target T, and T is more than 3P ([`lin3e269_high.target_room`](proof/e39_to_w48_pow.v#L292)). These inequalities leave room for the shorter child. Every price with this residue stays away from zero on its way through the train, so the row law needs no comparison of descriptors between the two stacks ([`lin3e270_range.target_bounds`](proof/e39_to_w48_pow.v#L269), [`lin3xw4_res.tier_seeds`](proof/xe2_to_xy4_adic.v#L26)).
At visit u, marker j ≤ u has u−j plain factors. Its price agrees with c in its last a base-four digits
when a ≤ 8·2^i·(u−j) and 2a ≤ [`lin3e35_kap.PbK`](proof/lin3e35_kap.v#L177) k ([`lin3xw7_clock.price_digits`](proof/f57_to_xw7_clock.v#L83)).
This one calculation gives the separation from the toll and handles the two prices used to compute a fee.

**Turns and the root.** A level advances in turns; in each turn the head brings one number to the rows on its right. A charge grows by a constant factor with every turn, and the **last turn** is the
first one at which it has reached its bound, so that another regular turn is no longer guaranteed ([`lin3e699_guard.lastTurnO`](proof/e270_to_e615_leaf.v#L756)); what follows is the stop.
At its cut C the root takes the price at marker ⌊C/2⌋, like every row. This price may still fall short of the toll of about 10.7·4^P, or even of AP = 8·4^P − 3P − 12 ([`lin3h78_wide.ap_form`](proof/e573_to_e601_four.v#L372)). The root then makes one more turn, like any other unpaid row ([`lin3xz1_state.table`](proof/xy2_to_xz1_pass.v#L246), [`lin3xy2_rows.choose`](proof/xy2_to_xz1_pass.v#L382)).
The cut and the last turn have one definition each, with the start as a parameter ([`lin3e671_law.rootDateO`](proof/e270_to_e615_leaf.v#L727), [`lin3e699_guard.lastTurnO`](proof/e270_to_e615_leaf.v#L756)). The theorem about the root covers both.

**The two halves of a turn.** Let a = 2^P0K(k) (in Coq also `pK`), and let y be the amount at the start of the last turn. Each half multiplies the amount by 256·1021, so a whole turn multiplies it by (256·1021)² = [`lin3e27_geo.lam2`](proof/lin3e27_geo.v#L16). With z for the amount at the opening of a half, the opening crossing is refused when a ≤ 5z, the second crossing when 5z < a ≤ 5·1021z, and the merge has a shorter child when 5·1021z < a and 11a ≤ 75·1021z. Otherwise the half is made. The second half has z = 256·1021·y ([`lin3e787_stop.stop_price`](proof/e20_to_xh4_ser.v#L89)).

| first refused contact | first half | second half |
|---|---|---|
| opening crossing | [`lin3xs4_stop.first_pass`](proof/e768_to_ya5_kstop.v#L47) | [`lin3xs4_stop.older_pass`](proof/e768_to_ya5_kstop.v#L63) |
| second crossing | [`lin3yb3_reg.pair_pass`](proof/v20_to_ya5_stops.v#L637) | [`lin3yb3_reg.pair_pass`](proof/v20_to_ya5_stops.v#L637) |
| merge, shorter child | [`lin3yb3_reg.pair_pass`](proof/v20_to_ya5_stops.v#L637) | [`lin3yb3_reg.pair_pass`](proof/v20_to_ya5_stops.v#L637) |
| none | the second half follows | [`lin3xs4_stop.first_pass`](proof/e768_to_ya5_kstop.v#L47) at the date q+1 ([`lin3xs8_stop.full_visit`](proof/ex1_to_ya1_cond.v#L105)) |

**When an opening crossing is refused, the last merge before it is full.** There are two passes for this. If that crossing opens a turn, nothing is behind the trail (`first_pass`). If it opens the second half, the second merge of the turn has left an older word there (`older_pass`). Whether the merge was also paid plays no part in the older word. After a full fourth merge the turn q is still an ordinary turn: the register climbs back and the root stands in a free state at the date q+1. There the first contact is refused, because the merge before it was full but not paid ([`lin3e308_test.next_paid`](proof/e206_to_e618_low.v#L403)). A turn needs its merges only to be full, 15D ≤ 352X ([`lin3e223_cycle.fullGates`](proof/e221_to_e308_gate.v#L150)); the next accepted crossing shows that a merge was paid ([`lin3e308_test.cross_pays`](proof/e206_to_e618_low.v#L389)). A turn is a walk to the shift and then the shift ([`lin3i39_tail.shift_first`](proof/e235_to_x75_room.v#L226), [`lin3i39_tail.shift_on`](proof/e235_to_x75_room.v#L239)).

Both passes are one theorem ([`lin3xt6_three.opening_read`](proof/h96_to_xt6_three.v#L39)): behind an accepted merge the next opening crossing is refused. It needs only a token in the last gap that is at least [`lin3e37_lean.L6K`](proof/e37_to_e127_toti.v#L22) and at most 64·4^P, for P = [`lin3e223_place.upperP`](proof/e221_to_e308_gate.v#L17), with residue 3 modulo 4, and behind a paid merge at least 12·4^PK+64, which is the room to lose one object ([`lin3xt6_three.openToken`](proof/h96_to_xt6_three.v#L21)). The token that the last turn carried has this form, and so has the slot that a merge of the same turn returned ([`lin3xt6_three.carried_open`](proof/h96_to_xt6_three.v#L25), [`lin3xt6_three.returned_open`](proof/h96_to_xt6_three.v#L34)). Two independent choices decide the reading ([`lin3xs8_wroute.slot_read`](proof/xm9_to_xs8_wroute.v#L33)): whether the last gap of the trail is wide or lean, and whether nothing or one older word is behind the trail.

| pass | last gap of the trail | behind the trail |
|---|---|---|
| [`lin3xs4_stop.first_pass`](proof/e768_to_ya5_kstop.v#L47) | wide or lean; wide if the merge before is not paid | nothing |
| [`lin3xs4_stop.older_pass`](proof/e768_to_ya5_kstop.v#L63) | wide or lean | one older word |

From any pair of a turn, one theorem takes the machine through the pairs that are left ([`lin3h94_pass.trail_pass`](proof/e708_to_v21_tight.v#L321)). It says where the pass ends, which does not depend on the pair ([`lin3h94_tail.trailEnd`](proof/lin3h94_tail.v#L47)), and what kind of words it leaves: all their gaps are wide, and behind the first word every head dies at least three tokens before the end of its trail. Only the first word may have a lean last gap. The exact places where the heads die are never needed. A head behind which the register falls enters the same induction one pair later ([`lin3xw6c_cross.cross_high`](proof/v20_to_ya5_stops.v#L61)).

In a lean gap one object has gone into the last word ([`lin3v21_tight.lastGap`](proof/e708_to_v21_tight.v#L193)). The trail leaves the register on one of three fronts: F1 or FE before the end of a word, FE or FV behind it. Two facts decide which: whether the first word of the trail is closed (its head is lean or has fallen) or keeps its wide gap, and the parity of the turns that are left ([`lin3xs8_wcore.trail_front`](proof/f01_to_xw2_walk.v#L68)). Behind the trail of a refused second crossing stands one more train. It is read by one law from every front: p markers and their gap add p+2 cells, F1 leads to FE, and the other two lead to FV ([`lin3f23_read.train_read`](proof/e724_to_xv5_poly.v#L50)). The trains of a slot, of the contact row and of a row that a register passes are read by the same law. A slot that takes a full head and one in which the register lands therefore differ only in the number of markers that the first word has taken ([`lin3yb2_route.crossing_land`](proof/v20_to_ya5_stops.v#L464)). Its width is counted without the head digit: the size is this width plus 0 on F1, 1−x on FE and 2−x on FV, for head digit x ([`lin3f27_link.frontAt`](proof/e556_to_i44_tape.v#L208)). Then every step adds the same number of cells for both digits: a marker one ([`lin3f27_link.marks_read`](proof/e556_to_i44_tape.v#L220): the first marker brings FV back to FE, or to F1 from the last digit 1), the end of a word two, and the older word of size P 2P+5 from F1 and 2P+6 from FE and FV, or 2P+5 from FV after a residue 1 ([`lin3v23_word.older_word`](proof/e724_to_xv5_poly.v#L124)).

Both ends of the range for a shorter child, 5·1021z < a and 11a ≤ 75·1021z, come from laws. The first is the crossing law. The second is 15D = 352X in deficits, the lower edge of the first strip, where the merge begins to leave a shorter child ([`lin3xu2_core.strip_at`](proof/e702_to_xd9_head.v#L208)).

**Two crossings.** When a second crossing is refused, the slot occurs one or three pairs after the start of the turn, in the first or the second half. Counting from the fourth pair gives the shorter crossing two extra turns. This gives a common calculation for both crossings on all three routes ([`lin3yb3_site.cpTurns`](proof/v20_to_ya5_stops.v#L489), [`lin3yb3_site.cp_read`](proof/v20_to_ya5_stops.v#L551)). Both origins and both halves also use the same short merge ([`lin3ya5_site.merge_tail`](proof/xu9_to_ya5_site.v#L442)). Let D be the deficit and X = 4^PK(k), where [`lin3e35_kap.PK`](proof/lin3e35_kap.v#L180) gives the width.
A full merge is 15D ≤ 352X, or 75·amount < 11a ([`lin3e787_stop.full_amount`](proof/e20_to_xh4_ser.v#L69)). A short merge gives 352X < 15D ≤ 480X ([`lin3xu9_site.merge_window`](proof/xu9_to_ya5_site.v#L190)).

**The borders of a pair.** Let R = a/x, the threshold divided by the amount at the pair. Each border is a change on the tape:
- **R = 5: is the crossing refused?** It is refused up to 5. Above 5 it is paid, and the merge after it is the one that falls short; then no marker or one drops.
- **R = 75/16: how many markers drop?** Above it finitely many, with one strip of [`lin3xu2_core.onStrip`](proof/e702_to_xd9_head.v#L204) for each number, and 75/16 is the limit of the strips. Below it the register lands in front of the train instead.
- **R = 15/4: does the register land?** Up to here the slot is a full head and the train keeps all its markers.

Between 15/4 and 75/16 there are two cases, with the border at R = 60/13,
that is 15D = 520X. From there down the gap of the slot pays for the landing and
stays broad, as on every other trail ([`lin3h94_pass.trail_pass`](proof/e708_to_v21_tight.v#L321)). Above it the
register does what the register of a row does above its strips: it drops markers
down to the floor, then falls as a whole train ([`lin3yb2_high.high_fall`](proof/v20_to_ya5_stops.v#L213)). Rows
and blocks use the same visit ([`lin3xu9_cast.visitHG`](proof/e702_to_xd9_head.v#L591)), the same numbers
([`lin3xx3_deep.deep_numbers`](proof/xx3_to_yb1_mslot.v#L35)) and the same tape ([`lin3xx3_fall.fall_shape`](proof/xx3_to_yb1_mslot.v#L97)).

Those numbers need one fact about the price: it lies near no rung, where the rest
of a train would be thinner than the floor ([`lin3xx3_deep.clearRungs`](proof/xx3_to_yb1_mslot.v#L33)). A row
has it from its residue. A block has it from its size
([`lin3yb2_high.deep_clear`](proof/v20_to_ya5_stops.v#L153)). With a = 2^pK and amount Y the excess 15D − 512X is
512a³(75Y − 16a) + 1920a²Y up to 40a². A rung is at 512a³h with h = a/(4·16^t).
While h is at least 1 both 75Y − 16a and h are integers: either they differ by a whole
step, or the second term, at least 400a³, keeps the price away. Below that,
75Y − 16a ≥ 1 is enough. The first rung, t = 0, is also the border 520X, so the
gap left by a landing is never thin.

In all three cases, full head, landing and fall, the slot becomes one head for the reader
([`lin3yb2_site.slot_head`](proof/v20_to_ya5_stops.v#L305)), so a refused second crossing without a cascade is
one case ([`lin3yb3_site.cp_read`](proof/v20_to_ya5_stops.v#L551)).

**The final visit.** Moving two pairs forward removes two turns of
PK(k)+3 cells each. The older word adds back that width. So every stop
leaves the register one or two cells above the width at the first
pair, on one of three fronts. The callers know no more than this, and the
stops do not record which exit they take ([`lin3xt6_route.leavesAt`](proof/lin3xt6_route.v#L63)).
This works for a pinch, a fold, a line and a child. The choice of stop is
independent of the way the return is read ([`lin3xs4_stop.widthAt`](proof/e768_to_ya5_kstop.v#L33),
[`lin3ya5_stops.last_visit`](proof/v20_to_ya5_stops.v#L660), [`lin3root_stop.over_contact`](proof/xv5_to_yb1_mroot.v#L34)).
Begin just before the shift at either origin. One theorem gives the final
visit of both roots at every level. It uses that the cut of the root is at most
the last turn q, and less than q before a full fourth merge, that the turns before q are paid, that turn q is not, and that the level has room
for a few more turns ([`lin3ya5_stops.last_visit`](proof/v20_to_ya5_stops.v#L660), [`lin3e700_space.turn_room`](proof/e445_to_i49_final.v#L193)). A crossing refused behind a full second merge leaves one
older word behind the trail ([`lin3xs4_stop.older_pass`](proof/e768_to_ya5_kstop.v#L63)).
This includes the first crossing at level 4 and the one at level 5.
After a full fourth merge the last visit is the first contact of the
next date. So the last date j is q or q+1, and the
register is measured at the first pair of j ([`lin3xs4_stop.finalVisit`](proof/e768_to_ya5_kstop.v#L94), [`lin3xs8_stop.full_visit`](proof/ex1_to_ya1_cond.v#L105)). The rear of a walk from u always has
j−u+1 saved positions. Its newest gap depends only on j.
So the rear is that of an ordinary row at its date j+1, and the register
reads it as it reads every row ([`lin3xy0_link.read_row`](proof/e764_to_ya6_gone.v#L190)). The route already
bounds the register. Apply the same height estimate at the last date and pass
its conclusion directly to the reader ([`lin3yb1_own.route_room`](proof/x32_to_yb1_grow5.v#L36),
[`lin3ze1_cover.level_contact`](proof/xz1_to_ze1_level.v#L17)).
Every pass and every reading behind it says the same thing: the machine
reaches a tape on which the register has come so far
([`lin3xt6_route.reaches`](proof/lin3xt6_route.v#L20), [`lin3xt6_route.reaches_step`](proof/lin3xt6_route.v#L21)). On a child this is the tape on which it starts.
A route is no more than this start: a front, a width between PK(k)+4 and 3·PK(k)+20, and the run to it. On all four
kinds the register has the same share of its range in reserve ([`lin3xs6_rel.entry`](proof/e134_to_i06_rear.v#L21)); the child needs nearly all of it, since it starts
in the upper quarter of its range ([`lin3f10_entry.child_entry`](proof/e122_to_i44_rear.v#L248)).
The other three routes start with one common bound on the cells passed
([`lin3i18_meter.startCap`](proof/e101_to_i18_meter.v#L235)). It lies below the altitude of every row
([`lin3i18_cap.meter_limit`](proof/e687_to_i18_cap.v#L13)), so no exact count is kept.

**The cut of a row.** The root and every row on both stacks use one rule: the cut is the first date with a price
past its bound, or the deadline ([`lin3e653_start.stop_spec`](proof/exv_to_exv_dates.v#L66)). The bound is the ceiling, except at a date
divisible by 4. There the row calls, and the bound is what a call can cost, 15A ≤ 352·4^P ([`lin3e653_start.within`](proof/exv_to_exv_dates.v#L52)).
The rule itself gives the paid prefix and the price at a cut before the deadline ([`lin3xz1_state.table`](proof/xy2_to_xz1_pass.v#L246)).

**The last call.** A call may be made at a price over the ceiling. The child is sent whole, and the gap that comes back is
still large enough for three more visits ([`lin3xv7_slot.last_call`](proof/xb1_to_xy3_scan.v#L28)). So such a date closes a block of four like any other
([`lin3e583_lift.fourCalls`](proof/e270_to_e615_leaf.v#L406)), and the deadline of the next row counts its visit. One date later the price is past the toll
([`lin3e653_start.after_call`](proof/exv_to_exv_dates.v#L78)): the cut is that date, and the row is paid with an empty slot ([`lin3xy2_rows.ends`](proof/xy2_to_xz1_pass.v#L334)).

**What to keep from a row.** Let u be the cut of a row and m its deadline. When u = m the row is **tied**.
If u < m and the price has reached the toll, the row is **paid**. Both cases retain the original slot at u.
An **unpaid** row is before its deadline, above its ceiling and below its toll. It makes one more turn, which leaves
a new slot at u+1 that either register can read ([`lin3zg_free.unpaid_turn`](proof/xy2_to_xz1_pass.v#L189)). This turn calls nobody.
The price at u determines which slot the row keeps.
The same choice supplies the visit, the slot and the reading rule
([`lin3zg_free.placement`](proof/xy2_to_xz1_pass.v#L42), [`lin3xy2_rows.choose`](proof/xy2_to_xz1_pass.v#L382)).

A slot saved at the deadline can be read at once.
An earlier slot can be advanced to the deadline by ordinary turns. This works even if the replacement
at u+1 is already at the deadline. Markers alone keep the front, and the
last of them sets the residue. All fronts therefore use the same rule for reading the slot
([`lin3xx3_fit.marks_unit`](proof/exi_to_xx3_fit.v#L107), [`lin3ya4_miss1.slot_both`](proof/h95_to_xx3_read.v#L107), [`lin3xy0_link.read_slot`](proof/e764_to_ya6_gone.v#L225)).

**Ties.** A tied row can always pay the toll. For the root this follows from its dates ([`lin3xw7_top.root_tied`](proof/exv_to_exv_dates.v#L149)).
Every row above it that ties inherits enough from the price of the entry below, the root included,
at the first multiple of four at or after that entry's cut ([`lin3xz1_pass.marks`](proof/xy2_to_xz1_pass.v#L482)). The last row below the contact row has the cut 49, 50 or 51 ([`lin3xw7_top.calendar`](proof/exv_to_exv_dates.v#L124)).
So the contact row gets ten visits in every case ([`lin3xz1_pass.contact`](proof/xy2_to_xz1_pass.v#L530)). The mass at each marker is its gain times a term of the
same recurrence ([`lin3e573_order.mass_mark`](proof/e318_to_i23_rows.v#L27), [`lin3h42_mass.clock_mass`](proof/h42_to_xg2_three.v#L13)). At visit 4t, marker 2t on the sending row
corresponds to marker zero at visit t−3 on the next row ([`lin3xz1_pass.adjacent`](proof/xy2_to_xz1_pass.v#L458)).
The root obeys the same law at the same dates ([`lin3root_row.clock`](proof/e415_to_e415_join.v#L86)), and its
first call sends the mass of the next entry ([`lin3h42_mass.clock_mass`](proof/h42_to_xg2_three.v#L13), [`lin3exv_rows.four_exact`](proof/e726_to_xu2_inst.v#L71)).
This also bounds the first row above it at the last root call ([`lin3xz1_pass.marks`](proof/xy2_to_xz1_pass.v#L482)).

To compare prices, let X = 4^P. Divide the mass (λ−1)x + κ by (λ−1)X.
The resulting quantity grows by a factor between three and four at the link.
To see why, put m = λ(4λ−3) and S = (4λ+1)(m+1). Then S(λ−1) = m²−1.
The gain in the row budget splits into the same two terms as in the price calculation
([`lin3e302_positive.factor_product`](proof/e237_to_xx0_contact.v#L461)). They are S·(128X(λ−1)−1) and 2048X²(m−1)−1.
Each retains at least seven eighths of its leading term, respectively 128Xm² and 2048X²m.
Together they retain 49/64 or more, enough for the three quarters we need
([`lin3e302_positive.gain_band`](proof/e237_to_xx0_contact.v#L483), [`lin3exv_law.price_band`](proof/exv_to_exv_law.v#L25)).

The opening uses the same two factors with λ = 256 and X = 16t⁴, where t = 2^P0K(k).
The token contributes 17(20t+1)(480t²−1). Bounding the two cubics together gives
bounds of degree fifteen in t ([`lin3e309_factors.price_factor`](proof/e237_to_xx0_contact.v#L552), [`lin3e309_factors.gain_bounds`](proof/e237_to_xx0_contact.v#L561)).
In the low digits t vanishes. Both corrected factors reduce to −1 and the token
contributes −17 ([`lin3e302_positive.pair_mod`](proof/e237_to_xx0_contact.v#L470), [`lin3e495_res.upper_mass`](proof/e495_to_e498_short.v#L55)).
Scaling the opening mass and the limit by nonnegative integers compares their ratio
directly ([`lin3e547_amount.start_band`](proof/e311_to_e525_entry.v#L173), [`lin3i04_start.sharp_limit`](proof/lin3i04_start.v#L10)).

For any input from zero through the child's minimum required amount,
the new mass is at most 90λ′X in the parent's units ([`lin3e311_kappa.small_input`](proof/e305_to_e311_small.v#L27)).
At the upper endpoint a single unit of incoming mass suffices to start the child
([`lin3e644_floor.level_floor`](proof/e445_to_i49_final.v#L74)). At zero this bounds the new offset.
One induction on κ therefore covers every row, including the root
([`lin3i23_rows.small_offset`](proof/e318_to_i23_rows.v#L477)). It changes the scaled price x/X by at most
one eighth. Thus if the sender has passed its ceiling, x/X ≥ 1/8 and the
next row has at least 3/8 − 1/8 = 1/4 of its scale at marker zero
([`lin3exv_edge.next_row`](proof/exv_to_zg_exit.v#L48)).
Each successive marker is worth at least three times as much. By marker 4 the row can pay the toll
([`lin3xy2_rows.tie`](proof/xy2_to_xz1_pass.v#L298)).

**Why the walk closes.** The next row supplies the tape it leaves on return.
The parent uses this one tape for the forward walk and the returning head.
A single induction gives both walks and the bound on growth
([`lin3xz1_pass.tower`](proof/xy2_to_xz1_pass.v#L567)). It starts from the rows present at the tenth visit at the top
([`lin3e623_top.ten_visits`](proof/e573_to_e601_four.v#L319), [`lin3e623_top.stackAt`](proof/e573_to_e601_four.v#L159)). It runs over one table for the whole level:
the root is the entry 0 and row j the entry j+1. All entries satisfy the same facts at their
cuts ([`lin3xz1_state.facts`](proof/xy2_to_xz1_pass.v#L236), [`lin3xz1_state.table`](proof/xy2_to_xz1_pass.v#L246)). The induction
ends at the root. Its deadline is its last turn, and the route then reads the register out of
the free row ([`lin3root_stop.over_contact`](proof/xv5_to_yb1_mroot.v#L34)).

A parent takes nine visits to open a child and four for each visit the child makes.
Thus the tenth visit at the contact row falls on the date 13·4^a−3 of a row with
*a* rows above it. The scheduled prices pay for all the visits before that date; the last
of them is [`lin3e641_seed.bound_age`](proof/e311_to_e525_entry.v#L403) a ([`lin3e648_mark.inward`](proof/e573_to_e601_four.v#L61), [`lin3e623_top.budgets`](proof/e573_to_e601_four.v#L207)).
Saving a row means that its tape is in place and its caller has reached the
corresponding date ([`lin3e636_base.overV`](proof/e235_to_x75_room.v#L176)). Each call adds one such condition
([`lin3e623_top.descend`](proof/e573_to_e601_four.v#L272)). The return reads them in reverse order.
At visit u, only markers
through ⌊u/2⌋ can occur on the tape. A row therefore needs a single bound on visits
([`lin3x17_row.rowPrefix`](proof/e595_to_e595_mass.v#L12)). One theorem certifies its markers at every
entry of the table, the root included, for both starting masses ([`lin3x17_row.carried_prefix`](proof/e595_to_e595_mass.v#L19)). Each child
starts above its minimum by the same argument ([`lin3e644_floor.level_floor`](proof/e445_to_i49_final.v#L74)).
The same induction pays for the first ten visits at the top on both paths
([`lin3e648_mark.inward`](proof/e573_to_e601_four.v#L61)). The marker tests still apply after that fixed schedule
whenever the price is below the ceiling ([`lin3ex6u_c_h50_bridge.fund_through`](proof/e415_to_e415_join.v#L28)).
This funds the last visit before the cut. At even date i, the prices
at i and i+1 belong to the same column, i/2. Together with the price
at i+2 they pay for a return. The first merge and placement use column
zero. Each later block of four visits uses the same test on its last
three prices ([`lin3ex6u_c_h50_bridge.rect_pair`](proof/e415_to_e415_join.v#L40), [`lin3i13_top.pair_plan`](proof/e724_to_xv5_poly.v#L234)).
The amount sent on the first request starts the next row. Each later
request applies the same update as that row's clock ([`lin3e570_ready.stream_law`](proof/e270_to_e615_leaf.v#L290)).
Both walks use these same descriptors and amounts
([`lin3e588_cost.stackValue`](proof/e573_to_e601_four.v#L18), which starts at the root as entry 0).

**Beyond the rows.** A visit either stays in the rows, and then it only climbs
([`lin3e583_pass.climbs`](proof/e270_to_e615_leaf.v#L108)), or it leaves them. Every visit beyond the rows is one request
([`lin3e529_install.exits`](proof/e53_to_e231_rear.v#L117), [`lin3e636_ports.deal`](proof/e235_to_x75_room.v#L29)). It has three parts: a stop of the register, a band for the
amount that comes back, and a class of words left behind the rows. There are two stops. The last row
sends its register over its end ([`lin3e582_cap.short_exit`](proof/e270_to_e615_leaf.v#L677)), or a new row reads the loose row that its
parent has sent ([`lin3e537_drive.loose_exit`](proof/e306_to_e534_residue.v#L131)). A parent passes on every request of its
child unchanged ([`lin3e673_carry.carry_exit`](proof/e558_to_e583_call.v#L42)). So the machine has to answer a stop only once, for any
rows ([`lin3e636_ports.answers`](proof/e235_to_x75_room.v#L31), [`lin3root_row.root_serves`](proof/e415_to_e415_join.v#L99)).

At height e an answer brings back between 4^(e−2) and 80·4^e. No exact price is needed
([`lin3h13_start.contacts`](proof/e235_to_x75_room.v#L66)). These two answers are proved for a train ([`lin3h13_trains.train_contacts`](proof/e235_to_x75_room.v#L102))
and for the line's words ([`lin3h13_words.word_contacts`](proof/e235_to_x75_room.v#L134)). At the words both are the crossing of a suffix
with a finite gap behind it ([`lin3h80_last.cross_gap`](proof/e242_to_f44_endv.v#L293)), the law that also serves the far side. They are all that distinguishes the two
origins here. An answer takes the register from height h to a greater height e and can spend up to
4^(e+3) of the gap g. Both origins keep g + 2·4^(h+3) ≥ 3·4^i for a reserve i
([`lin3e532_budget.creditAt`](proof/e311_to_e525_entry.v#L127), [`lin3e602_drive.kept`](proof/e311_to_e525_entry.v#L150)), and with e+3 ≤ i the bound survives the
answer ([`lin3e532_budget.spend`](proof/e311_to_e525_entry.v#L132), [`lin3h13_start.rear_turns`](proof/e235_to_x75_room.v#L77)).

**The root as an ordinary row.** Write o = 0 for the regular opening
and o = 1 for the line. Start the ordinary row with the balance at
indices 12−3o and 1−o, the opening of the free row. The balance of the free
row obeys the recurrence of the row, so the two agree at every date q
([`lin3root_row.clock`](proof/e415_to_e415_join.v#L86)). The marker index is ⌊q/2⌋ on both sides, and the price
tests agree ([`lin3e648_root.mass`](proof/e573_to_e601_four.v#L74), [`lin3e648_root.limit`](proof/e573_to_e601_four.v#L79)). The root's opening
and the amounts it sends to the child are therefore those of the ordinary row.
The turns of the free row begin at date 1, but the
invariant of the table already holds at date 0 ([`lin3ex6_wave.carried_first`](proof/ex6_to_ex6_wave.v#L218)). Up to its
first unpaid date the root is therefore a paid prefix by the same theorem as
the rows above it ([`lin3e648_mark.inward`](proof/e573_to_e601_four.v#L61), [`lin3ex6u_c_h50_bridge.fund_through`](proof/e415_to_e415_join.v#L28)).
Funding, the exit after each pair and the four-turn blocks then need no
argument of their own ([`lin3ex6u_c_h50_bridge.rect_pair`](proof/e415_to_e415_join.v#L40)).

The first three ascents and a short exit lead to date 5.
If more rows follow, four more turns save the child with empty slots at date 9. The same four turns create the child inside the stack
([`lin3e583_nine.birth`](proof/e318_to_i23_rows.v#L94)). The next three preparatory turns are part
of the child's first visit.

The short row determines the price of the return. For q = 1 + (4P+8), its
reading I satisfies 4^q ≤ 2I ≤ 4·4^q and its mass is at most 8·4^q. The
enclosing calls preserve that register. These bounds are all that the exit asks
([`lin3e529_install.turnStop`](proof/e53_to_e231_rear.v#L120)). At a loose row the deficit lies between half and three halves
of the threshold ([`lin3e306_contact.looseStop`](proof/e306_to_e534_residue.v#L56)), enough to price the answer of a train
([`lin3e366_ends.loose_death`](proof/e206_to_e618_low.v#L249)) and of a frozen word ([`lin3h13_words.word_contacts`](proof/e235_to_x75_room.v#L134)).

Every return over a train is one law ([`lin3e366_drop.train_death`](proof/e478_to_e478_gen.v#L109)), and it asks only for a margin. A step of a register keeps its margin.
It also keeps the half of the range: a register without a head in the lower half gets the head digit 0 at a turn, and one with the digit 0
comes back to the lower half ([`lin3e714_read.lower`](proof/e134_to_i06_rear.v#L270), `next_low`). A register with a margin and the digit 0 dies in the gap
([`lin3e366_drop.register_dies`](proof/e478_to_e478_gen.v#L91)). So a register that starts in the lower half with a margin crosses the train,
reads the word behind it, and dies in the gap with the digit 0. The new counter is then at least 4·4^e and at most the counter before plus 9·4^e,
where e is its length at the end, and the gap pays at most 64·4^e. A loose row and the turn of the last row are two uses ([`lin3e366_ends`](proof/e206_to_e618_low.v#L227)).
The start of a level is the third ([`lin3e359_cross`](proof/e197_to_e356_size.v#L157)): the register behind the first pair has a margin of a fifth, and a regular level
reads a train, a gap, one marker and a rear (`regular_fall`), while the other opening dies in the gap (`bounded_drop`).

**Calls on a line.** The parent takes three preparatory turns from its date
4u+9 on. At its date 4u+12 it sends the child the amount for visit u. A bound at
date 4m+8 funds every four-turn block through index m ([`lin3e623_top.budgets`](proof/e573_to_e601_four.v#L207)).
By its cut C the child can make M visits whenever 9+4M ≤ C
([`lin3xw7_top.calendar`](proof/exv_to_exv_dates.v#L124), [`lin3xz1_pass.row_walk`](proof/xy2_to_xz1_pass.v#L407)).

After the last call the parent walks on to its cut, and then to its
deadline. One law gives this for the root and for every row above it,
with the actual suffix returned by the child ([`lin3xy2_tape.arrive`](proof/lin3xy2_tape.v#L18),
[`lin3xz1_pass.row_walk`](proof/xy2_to_xz1_pass.v#L407)).

For a saved token G, let C be the child's place and u the amount sent.
The saved gap loses at most 4^(C+1). The bill costs at most another
8·4^(C+1) and exceeds any increase in the saved gap. Thus
G − 9·4^(C+1) ≤ u < G ([`lin3e560_gap.saved_interval`](proof/e270_to_e615_leaf.v#L305)). So every amount from 4^(C+4) on
opens the gate to the next row and pays its toll ([`lin3e583_nine.gate`](proof/e318_to_i23_rows.v#L78)). The descent and the payment
at date three both use this. Whether the seed is narrow or large only depends on the amount.

**One opening for every number of rows.** Let M = k−4 be the number of rows above
the root. It is zero at level 4 and one at level 5.
Where the text says "row two" or "the second row", it counts the root as the first row: it means the
first row above the root, which is entry 1 of the table. Number the root 0, so that row M
meets the register at the right end first. One induction covers all M ([`lin3e623_top.descend`](proof/e573_to_e601_four.v#L272)).
A fresh register stands in the row at date 1, the root included. Three visits later a short register is ready
([`lin3e583_four.first_exit`](proof/e270_to_e615_leaf.v#L602)). If another row follows, one short
exit and four visits start it with a narrow seed ([`lin3e583_nine.birth`](proof/e318_to_i23_rows.v#L94)), and
that row makes its own four visits. If none follows, the register at the right end pays and starts the contact row, row M+1.
At level 4 the root itself is the last row, so the level needs no opening of its own.

Write e for the height of the register on the root's tape and C = 4P+8 for the width of the second row.
The two origins differ in e: for the regular opening e+3p+5 = C with p = P0K(k)
([`lin3zh0_arrive.first_gap`](proof/e623_to_w03_size.v#L17)), and for the line 4e+22p+38 = 4C ([`lin3i25_sizes.exit_gap`](proof/e415_to_e415_join.v#L157)).
The descent asks only for 20 ≤ e and e+M+8 ≤ C ≤ 2e−10 ([`lin3e623_top.ten_visits`](proof/e573_to_e601_four.v#L319)). The first register of the root and the
register that a row receives from its first contact both hold about 4^e, and one lemma puts either into the first gap ([`lin3e564_small.start_gap`](proof/e270_to_e615_leaf.v#L538)). All heights then follow
from e, C and the row number.

If a row has made v visits when its child asks for a turn, the row below it has made 4v+12.
Row M pays on its fourth visit. Counting visits as an ordinary row, the root
has then made 8·4^M−4, which is 4 at level 4 and 28 at level 5.

The induction follows both payments through the same callers
([`lin3e623_top.descend`](proof/e573_to_e601_four.v#L272)). Each caller can climb once or pass on
a request, and it waits for any amount that may return. The answer selects the
amount and the suffix ([`lin3e636_ports.issue`](proof/e235_to_x75_room.v#L34), [`lin3e636_ports.serves`](proof/e235_to_x75_room.v#L37)). At every height, including
the root, the caller prepares for three visits and carries the payment
on the fourth ([`lin3e636_base.to_fourth`](proof/e235_to_x75_room.v#L192), [`lin3e636_base.parent_service`](proof/e235_to_x75_room.v#L204)). The return uses the
same step for its walks ([`lin3i36_visit.over_visits`](proof/e556_to_i44_tape.v#L278)).

The first payment occurs at root date 8·4^M − 4. At the exit height E,
the reserve i ≥ E+3 leaves at least 4^(E+3) cells of the gap
([`lin3e599_cross.cross_budget`](proof/e311_to_e525_entry.v#L493), [`lin3e623_top.farPays`](proof/e573_to_e601_four.v#L171)).
The payment buys four more visits on row M and starts the contact row, which is row M+1.
The contact row takes two visits to prepare a pair, a third to obtain the second
payment, and seven to finish. Its tenth visit puts the root at ordinary visit
13·4^(M+1) − 3 ([`lin3zh2_arm.ten_base`](proof/e573_to_e601_four.v#L130), [`lin3e623_top.ten_visits`](proof/e573_to_e601_four.v#L319)).

The induction starts at a fresh register in row i, so the root begins like every row below it. In eight visits row i sends the next row its
seed ([`lin3e623_top.eight_visits`](proof/e573_to_e601_four.v#L239)), and the first contact of that row leaves a fresh register there ([`lin3e623_top.descend`](proof/e573_to_e601_four.v#L272)).

Both origins make this way by one theorem ([`lin3e623_top.ten_visits`](proof/e573_to_e601_four.v#L319)). It asks for a register at the root with enough
credit, for the two contacts of its kind of level, and for one number s, the size of the far side and of the register that
crosses it together. Whatever the far side is, a frozen register, a train or the word that a child left, the register
leaves a suffix of size s, s+1 or s+2 and pays about 4^s ([`lin3e626_kind.crosses`](proof/e242_to_f44_endv.v#L35)). The rows learn nothing else about it.
What a register leaves follows from its kind and from whether it has a head digit: with one it dies and leaves a train, without one
it stops as a frozen word, and that word leaves the same train when it is woken ([`lin3e136_frz.leftBy`](proof/e136_to_e608_balance.v#L221)). Three of these six words are
the suffixes, the other three stand at the far end of a level ([`lin3e476_step.right_at`](proof/lin3e476_step.v#L10)).

The crossing itself is the step that the rows use, with blank tape as the tail. A contact is a row of the table of contacts,
a train is read marker by marker, and one margin around the value holds throughout: no exact value is needed.
Every contact wakes every frozen word ([`lin3e131_tgw.word_impact`](proof/lin3e131_tgw.v#L118), [`lin3h80_wake.word_wakes`](proof/e242_to_f44_endv.v#L45)), and one theorem crosses the word for all of them
 ([`lin3h80_wake.cross_frozen`](proof/e242_to_f44_endv.v#L78)): the row of the end that the woken train has says what the register becomes. The train that a dead register
left is crossed by the same kind of law without a contact ([`lin3h80_wake.cross_dead`](proof/e242_to_f44_endv.v#L102)). So a register of kind KE or K1 crosses each of the three
suffixes ([`lin3h80_wake.cross_suffix`](proof/e242_to_f44_endv.v#L117)). A register of kind KV crosses the far train, with either end
([`lin3h80_wake.cross_train`](proof/e242_to_f44_endv.v#L170)), or a stopped register with a one behind it. On blank tape a margin of an eighth of the range is enough for the suffix and the price
([`lin3h80_last.margin_leaf`](proof/e242_to_f44_endv.v#L241)). Two words often stand one behind the other. The register crosses the first with a margin of a fifth, takes
the blanks in between into its gap and meets the second with an eighth ([`lin3h80_last.open_gap`](proof/e242_to_f44_endv.v#L277)). One case has no contact: at residue 0 the KV register meets the stopped word with no blank between
them and simply grows by it ([`lin3e621_exit.zero_row`](proof/e242_to_f44_endv.v#L329)).

**Growth.** A row with deadline m and width P has an **allowance** of m(P+4) for the growth of a register.
The next width is 4P+8, so a child visit costs exactly 4(P+3).
At a cut u the next deadline a satisfies 4a+8 ≤ u, even at the root of a line.
The return needs at most m+1−u passes of width P+3. Together these leave
at least seven passes for the reader, including one extra root pass.
Each reading spends at most the difference between its allowance and that of the next row
([`lin3xy0_link.rowRise`](proof/e764_to_ya6_gone.v#L138), [`lin3xz1_pass.charge`](proof/xy2_to_xz1_pass.v#L427)). The differences add up to the first allowance minus the last.
For example, [`lin3yb1_own.last_credit`](proof/x32_to_yb1_grow5.v#L18) bounds the first allowance by fifteen top widths, so the stack grows by at most five widths of the contact row on either start ([`lin3ze1_cover.level_contact`](proof/xz1_to_ze1_level.v#L17)). This uses only that the first unpaid date is at most the last turn, and holds from the first line on.

**How a child starts the next line.** The register of a child comes back with head digit 0. On a pinch,
a fold and a line it has head digit 1. On those three the meter follows the register, while the child waits
with the word that its register will read. Both arrivals take the same steps of the register
([`lin3xt6_route.meets`](proof/lin3xt6_route.v#L17), [`lin3xt6_route.reaches_step`](proof/lin3xt6_route.v#L21)), and nothing between the last visit and the contact row
uses more than that. The saved markers of a date take either register to the front of the rear. They add
their number to its width, and at most two cells remain open ([`lin3xt6_route.leavesAt`](proof/lin3xt6_route.v#L63), [`lin3xy0_link.read_row`](proof/e764_to_ya6_gone.v#L190)).

A pinch has one more word to read at its start, the units and the gap of the dead register. Nothing here needs an
exact number. The marker that the dead register leaves lies between F and 3F, for the size F of its range, so the new
register has the width of a fold's less one and a value in the middle third of its range ([`lin3i18_meter.pinch_rep`](proof/e101_to_i18_meter.v#L237),
[`lin3i05_unit.restart_margin`](proof/e20_to_xh4_ser.v#L230)). The gap is as wide as a marker and has residue 1 ([`lin3e140_gap.gap_range`](proof/e101_to_i18_meter.v#L219)). With that
the register reads the dead word and the first unit like any other train ([`lin3e366_drop.train_step`](proof/e478_to_e478_gen.v#L79)).

A root that calls at its first unpaid date has its cut one date later and grows the register by one step less.
This happens only when that date is divisible by 4, and then one step is to spare ([`lin3w11_size.visits`](proof/ex4_to_xp0_read.v#L81),
[`lin3yb1_own.route_room`](proof/x32_to_yb1_grow5.v#L36)). So one lower bound holds in both cases, and a register with either head digit reads the root and then the stack. The way from the tenth visit over the contact row is one theorem for every number of
rows above the root, level 4 with none included ([`lin3root_stop.over_contact`](proof/xv5_to_yb1_mroot.v#L34)). The register reaches the
contact row between 2T+4·P0K+16 and 13T cells high, where T is the contact size and P0K is [`lin3e35_kap.P0K`](proof/lin3e35_kap.v#L176), about an eighth of the width at the root
([`lin3ze1_cover.level_contact`](proof/xz1_to_ze1_level.v#L17)). It crosses that row by one theorem for either head digit ([`lin3zh8_top.cross_contact`](proof/f80_to_zh8_top.v#L25)).
Level three, where the root itself is the contact row, uses the same step ([`lin3zh8_top.over_row`](proof/f80_to_zh8_top.v#L52)), and its suffix lies in the same bounds.
Only here do the four kinds of level part. A pinch, a fold and a line
are at the rear, where the next level starts, and one theorem goes on to its tenth visit, from level three too ([`lin3zh8_top.next_tenth`](proof/f80_to_zh8_top.v#L67), [`lin3ze1_cover.level_step`](proof/xz1_to_ze1_level.v#L33)).
A child crosses the suffix as well, opens a line and takes it to its tenth visit. This is one theorem for level 4 and all later children ([`lin3xy6_step.child_end`](proof/xy6_size_to_step.v#L47), [`lin3ya4_cover14.step_child`](proof/xz1_to_ze1_level.v#L47)).
It asks only that the suffix lies in the general bounds ([`lin3f49_tail.tailWidth`](proof/e623_to_w03_size.v#L124)). The line behind it accepts any size down to one P0K below its own contact size ([`lin3v17_lsize.lineWin`](proof/ex1_to_ya1_cond.v#L29)).

The final suffix of size p starts at a KE register of height q with h head digits. It crosses as on the far side
([`lin3h80_wake.cross_suffix`](proof/e242_to_f44_endv.v#L117)). The first marker of the death train costs exactly as much as either frozen wake.
The marker leaves height q+1 and the wake leaves q+h. In both cases
the next marker has zero initial charge, and the same train of p+1 markers
then runs from either height ([`lin3e714_train.unit_train`](proof/e478_to_e478_gen.v#L51)). A frozen
wake changes the head count from h to 1−h. On the V
form the second change cancels the first, including its effect on height. All three endings leave a
height between q+p+3 and q+p+5, and only K1 changes the head count to 1−h. The incoming margin bounds the length
of what was read by 4^q ([`lin3f84_kind.far_end_d4`](proof/c5_to_f84_kind.v#L66)).

On a child h = 0. At final height v+1 the register leaves a short suffix of size v−1, preceded by
one extra blank in the K1 case ([`lin3h23_blank.short_tail`](proof/c5_to_f84_kind.v#L51)). That blank joins the gap at payment.
The parent that dies behind the child changes its blanks by at most 4^(3q+7), q = 4p+11 ([`lin3f28_entry.child_gap`](proof/f02_to_f02_last.v#L35)).
The reserve of the opening lies above this, so only the size of the register that ended is needed for the gap of the line.
The next line can read the resulting tape without recovering the register ([`lin3f85_top.paid_end`](proof/xy6_size_to_step.v#L17)).

At every level k from 3 on, put F = 4^(k−2) and let T be the register size of the contact row.
Then 3T + 8 + 8F = 736F² ([`lin3v05_band.centered`](proof/e623_to_w03_size.v#L76)). On the next level F quadruples,
so the new size is 16T + 40 + 32F ([`lin3v05_band.row_prices`](proof/e623_to_w03_size.v#L86)). The same equation controls how much tape can remain
after a contact at either end ([`lin3v05_end.end_facts`](proof/e623_to_w03_size.v#L171)).

Count the rows above the root from j = 0. Row j has register size `lin3e38_lvl.PL k (2+j)`, and
the contact row has j = k−4. Every size in the statements about rows is written this way.

There is a useful way to estimate the height after many rows. A width P becomes 4P+8, a gain of
3P+8. The corresponding height gains 3P+9. Their difference thus increases by exactly one per row
([`lin3i25_sizes.farE_balance`](proof/e415_to_e415_join.v#L146)). The final height alone determines the reserve
needed for the inward trip ([`lin3v19_floor.resOf`](proof/ex1_to_ya1_cond.v#L57)).
The proof uses the resulting interval for the height
([`lin3v17_lsize.lineWin`](proof/ex1_to_ya1_cond.v#L29)) to pass from the child to the line. This interval gives the opening bounds and the length of tape that can remain after the next contact ([`lin3v17_lopen.line_bounds`](proof/ex1_to_ya1_cond.v#L40), for every number of rows).

At the row j of size P the height is thus known before and after the walk over it:
before it is P + j − 3P₀ − 5, and after it is 2P + j − 3P₀ − 1, where P₀ is [`lin3e35_kap.P0K`](proof/lin3e35_kap.v#L176)
([`lin3zh0_arrive.heights`](proof/e623_to_w03_size.v#L30)). The entry of a level and the end of a line both use these two numbers,
with j the number of rows above the root.

## 5. General laws and computation
- **In the step, by general laws.** The four cases in section 3 hold for every level from four on.
  The following are some of the ingredients.

  - A trail of index i is the row of its tokens t₁(i), t₂(i), t₃(i), … . One turn answers the first m+1 of them by m+1 tokens of index i+2
    and leaves the register in front of the last gap, with the landing r = `remT` (i+2) (m+3) ([`lin3e94_trunc.trail_turn`](proof/lin3e94_trunc.v#L73)).
    What the machine does with this gap is a premise of the turn. It may be paid in full, fall to a lower marker, or drop several markers.
    In each case the walk back closes the next trail. The next gap comes from the token recurrence alone ([`lin3e494_follow.next_gap`](proof/e210_to_e690_price.v#L333)).
  - The sizes of the registers follow one identity. If P = PL(k,i), then P + 2L(i) = 46L(k−1+i) + 12 ([`lin3e38_lvl.PL_fam`](proof/e38_to_e239_charge.v#L16)).
    Removing an initial D decreases the block index and the cell count by one each. After the leading digits are known, only a short suffix determines the excess of cells over digits ([`lin3e35_kap.pad_digits`](proof/lin3e35_kap.v#L33), [`lin3e35_kap.center_cells`](proof/lin3e35_kap.v#L53)).
  - One reader keeps the h base-four digits immediately above the units place of T and the entire quotient ⌊T/4^(h+1)⌋ ([`lin3z09_word.digits_eq`](proof/lin3z09_word.v#L96)). The climb requires that quotient to be zero or one. Both landings read the same digits and check their own bounds.
  - Whatever a register reads, it is not followed letter by letter. When it meets a frozen word, it leaves a row of digits on the left side, whose value is four times the value less the gap, plus 4 ([`lin3e55_aoff.push`](proof/e29_to_e55_aoff.v#L30)). Such a row is a register again after at most 24q+32 cells ([`lin3e55_aoff.wake`](proof/e29_to_e55_aoff.v#L100)). These cells lower its value and the gap by the same amount, so the value less the gap is known, and so is the count of all cells. This one law serves the blocks of the list ([`lin3e451_pairs.list_push`](proof/e21_to_e196_balance.v#L156), [`lin3e451_pairs.list_wake`](proof/e21_to_e196_balance.v#L177)), the parent of the first pair ([`lin3e196_born.collision`](proof/e137_to_e293_walk.v#L126)) and the register at the end of a level ([`lin3e76_res.stop_pass`](proof/lin3e76_res.v#L147), [`lin3e95_even.stop_back`](proof/e77_to_e98_inst.v#L38)).
  - A block that wakes in front of a wide gap overflows, and the count and the rest of the gap are exact ([`lin3e451_pairs.list_ends`](proof/e21_to_e196_balance.v#L191)).
  - On overflow, changing the first digit from two to three adds one cell in all three encodings ([`lin3e136_frz.freeze`](proof/e136_to_e608_balance.v#L241)).
    With one head left, the same prefix appears before each of three possible trains ([`lin3e136_gap.death`](proof/e136_to_e608_balance.v#L183)).
    The incoming counter ends in two zeros and the outgoing counter in a one and a zero. The machine must have moved.
  - Seen from outside, a level is one payment. A row of blanks stands in front, the price of the level is taken from it, and the rest is the gap that the death leaves ([`lin3e96_ind.pinch_death`](proof/e74_to_e96_ind.v#L152)).
    The price has two parts ([`lin3e91_chain.rowPrice`](proof/e74_to_e96_ind.v#L83)). The last turn of the level before takes the level time and 178a+55, where a = (4^(m+1)−1)/3 belongs to the new level ([`lin3e84_seq.turnPrice`](proof/e74_to_e96_ind.v#L24)). The start reads V(0) + 6p + 24 blanks ([`lin3e91_chain.startPrice`](proof/e74_to_e96_ind.v#L79)).
    Each part also contains the death of one register, Uout + Kd at its own size. The visits between them take nothing from the row, because each lives on the row that the one before has left.
  - Every cycle is one round trip. A row of blanks returns through the A stack and becomes the gap of a fresh register of width p.
    This register walks over the B stack and falls, and the row it leaves returns through the B stack to a fresh register of width p+1 ([`lin3e25_body.trip_in`](proof/e22_to_e57_ev.v#L558), [`lin3e25_body.trip_out`](proof/e22_to_e57_ev.v#L574)).
    For odd m it falls at its own size ([`lin3e23_body.fall`](proof/e22_to_e57_ev.v#L240)). For even m one block is left: the register first drops one size, reads the block,
    and then falls in the same way ([`lin3e23_body.fall_even`](proof/e22_to_e57_ev.v#L261)).
    The first cycle, a full cycle, the last stop and the two table columns all use this trip.
    A pass ends at a stop ([`lin3e25_body.StopAt`](proof/e22_to_e57_ev.v#L493)), and a returning row leads to the next stop ([`lin3e25_body.Turn`](proof/e22_to_e57_ev.v#L496)).
    So a cycle has two halves. The register of visit j takes the first marker of its train, which leaves one mark more on the A stack, and it overflows behind that marker ([`lin3e25_body.cycle_row`](proof/e22_to_e57_ev.v#L600)). The row then turns to visit j+1 on this longer stack, and each blank of it over the last mark goes into the gap. This turn is one theorem for the first visit, for every later one and for the stop of an odd level ([`lin3e25_body.visit_turn`](proof/e22_to_e57_ev.v#L585)).
    A table column has no such marker step: its register falls through the whole train, so the stack stays the same. Both columns are two turns on the stack of the stop with one overflow between them. The input changes only the first turn ([`lin3e25_body.memo_prefix`](proof/e22_to_e57_ev.v#L507)).
    The first overflow leaves a row of A − 2 blanks. The child pays a price that depends only on A and on the part Y of the value that is left behind the gap, so one theorem gives both columns for both parities ([`lin3e67_pre.prefix_law`](proof/e25_to_e67_next.v#L189)).
  - The width p determines the number of cycles. Write m for the lock parameter `m0`.
    Since 3p+10 = 46·4^(m+1), the
    integer part of log₂(3p+10) is 2m+7. The count is therefore
    ⌊(2p+1−⌊log₂(3p+10)⌋)/4⌋ ([`lin3e63_step.kOf`](proof/e63_to_e72_lev.v#L44), [`lin3e69_seq.kOf_val`](proof/e63_to_e72_lev.v#L335)).
    Number the opening visit zero and cycle i as visit i+1. Write a = (4^(m+1)−1)/3 and L = (4^(p+1)−1)/3.
    At visit j, the counter value x and price V satisfy 15x = (1440a+828)·16^j + 960a+312 and
    15V = 4096·16^p − 480·4^p·x − 76 ([`lin3e74_cyc.xs15`](proof/e74_to_e76_ev.v#L45), [`lin3e74_cyc.visit_price`](proof/e74_to_e76_ev.v#L91)).
    The register of visit j leaves a row of V + 8L − x + 8 blanks ([`lin3e74_cyc.visitN`](proof/e74_to_e76_ev.v#L22)), and this row returns as V−24L+3x−320a−108 blanks behind the next train ([`lin3e74_cyc.visitFb`](proof/e74_to_e76_ev.v#L17)). The visit there reads only V(j+1) + 6p + 20 of them ([`lin3e74_cyc.visitU`](proof/e74_to_e76_ev.v#L23)). The other 4+GK(m+2,j) stay on the tape as a gap of the list ([`lin3e76_gap.visit_free`](proof/lin3e76_gap.v#L74)).
    So a visit starts with exactly the blanks that it reads, and all others belong to the tape behind it ([`lin3e23_body.SA_split`](proof/e22_to_e57_ev.v#L310)). Each extra blank in the row of the start goes to this tape too ([`lin3e74_c0.start_extra`](proof/e74_to_e91_irr.v#L54)).
    The start of a level is a register of the same kind, with the counter x(0). It stands at the same gap 6L − x − 138a − 46, crosses its train by the same theorem and reads V(0) + 6p + 20 blanks ([`lin3e74_cyc.visit_fresh`](proof/e74_to_e76_ev.v#L142), [`lin3e74_c0.start_SA`](proof/e74_to_e91_irr.v#L80)). Its other blanks stand behind the whole list, and only the death takes a fixed price from them.
    An irregular start contributes at least 1000·16^p extra cells, enough to pay for the last sweep ([`lin3f40_gap.level_dies`](proof/lin3f40_gap.v#L23)). There the register that has crossed its own train also crosses the train of the parent with its short end, and then freezes on the blanks behind; both together are one law ([`lin3e366_drop.train_return`](proof/e478_to_e478_gen.v#L135)). Its price is never computed exactly: a lower and an upper bound suffice inside the proof ([`lin3f40_gap.start_gap`](proof/lin3f40_gap.v#L45)). The next line needs only that the gap which the death leaves is 2 modulo 4 and at most 140000·64^p ([`lin3e200_size.last_gap`](proof/e112_to_e216_room.v#L169)).
    One rule covers each index before the stop ([`lin3e76_res.cycle_at`](proof/lin3e76_res.v#L193)): a visit puts its marker and the next gap in front of the list and changes nothing behind them. So the tape at visit j is the list of the gaps j, …, 1 in front of whatever list the start has left ([`lin3e76_res.to_visit`](proof/lin3e76_res.v#L207)).
    Write X = 16^p. If j+d ≤ listEnd(m+2), the gap GK(m+2,j) is at most 256X/16^d ([`lin3e76_gap.GK_room`](proof/lin3e76_gap.v#L42)). Let k be the cycle count. At the last wake gap take d = 0 and use j = k for even m or j = k−1 for odd m. One index earlier d = 1 gives a sixteenth of this bound.
    Call the register before the stop the last visit: visit k for odd m, visit k+1 for even m. The stop has one marker more than it, with the same number of letters. If the last visit has the value V behind the train and the input A, the stop has the value 16V + 128·4^q·(240a+78) + 76, where q counts the markers of the last visit, and its count is four times A − V plus 240a+56 ([`lin3e76_res.last_turn`](proof/lin3e76_res.v#L68)).
    For even m the last visit first takes a marker of its own and leaves two tokens. Then it meets the train at the price 4x(k+1) + 94·4^p
    ([`lin3e76_num.price1`](proof/e72_to_e76_num.v#L134)), and behind the train its value is V(k+1) ([`lin3e76_num.terminal_prices`](proof/e72_to_e76_num.v#L148)).
    At both parities the last visit overflows, and its row of A − 2 blanks stands in front of the list of the level ([`lin3e76_res.last_row`](proof/lin3e76_res.v#L217)). From there on there is one proof: the row turns to the register of the stop, as in every column of the table ([`lin3e84_level.level_turns`](proof/e56_to_e84_odd.v#L80)), and this register passes the list ([`lin3e76_res.stop_real`](proof/lin3e76_res.v#L233)).
    The gap at the stop is the one that the table of the level leaves for the row of the last visit. So the argument Y of the final pass is the growth of the input from the last visit to the stop, plus 80a + 26 ([`lin3e76_res.stop_growth`](proof/lin3e76_res.v#L121)). Let c be the factor of the counter value x in the price of the last visit, 1 for odd and 4 for even m. Then one formula in c gives Y ([`lin3e76_res.stop_val`](proof/lin3e76_res.v#L123)). It lies between 145X and 512X for even m, and between 3072X and 3200X for odd m ([`lin3e76_res.stop_range`](proof/lin3e76_res.v#L132)). These estimates bound the value of the input word from below and give enough room to wake the next register ([`lin3e98_real.wake_real`](proof/e98_to_e106_ev.v#L56)).
  - The last register of a level wakes into the same state on both kinds of level, and what follows depends only on the next gap. Put q = 4p+11 and D = 4^(q+1). Let I be the value with which the register meets the marker and h the last gap of the list. Behind the marker it has q+1 letters and the value 4I + 28 − h ([`lin3e112_join.wake_join`](proof/e112_to_e216_room.v#L67)).
    For odd m this value lies between 19D/8 and 3D. The register goes on, and the level folds. For even m it lies between −D/20 and −D/8192. The gap is wider than the value, and the register freezes in it: that is the child ([`lin3e109_alt.level_ratio`](proof/e109_to_e112_eb.v#L30), [`lin3e112_join.EB_join`](proof/e112_to_e216_room.v#L111)).
  - At the end of a pass put F = 4096X and let K be the input of the last visit less 264a + 82. The count, the cells and the head digit of the register that comes back add up to K − 4 + c, where c is the number of cells it has taken from the gap in front of it ([`lin3e95_even.stop_back`](proof/e77_to_e98_inst.v#L38)). So the register and its gap together do not depend on c. The table price t is linear in the input of the stop, so t − K depends on the two registers through Y alone, at both parities. In fact 15(t−K) = 22F² − (2400a+770)F + 15Y − 1200a + 60p − 287 ([`lin3e106_ev.net_law`](proof/e98_to_e106_ev.v#L177)).
    The register is still a frozen word when the left end sends its own register towards it. With Λ the room left over at that moment, the new register has the value T = Λ − D − 3q − 3. The same calculation that bounds the gaps gives D ≤ 5T and T < D, and 225T is a multiple of four ([`lin3e109_poly.child_ratio`](proof/lin3e109_poly.v#L108), [`lin3e109_poly.T225_mod4`](proof/lin3e109_poly.v#L76), [`lin3e112_eb.child_room`](proof/e109_to_e112_eb.v#L73)).
    So the child is an ordinary contact at an even residue. The register from the left reaches the frozen word, and wakes it as at any other contact. One law covers every wake that leaves blanks behind, and it counts the cells whatever wakes ([`lin3e126_frz2.frozen_t1_law`](proof/lin3e126_frz2.v#L103)). Here the wake is the whole life of the child, down to blank tape. After it the register reads one digit pair more and dies in the gap that is left. The count of cells gives the exact position ([`lin3f07_parent.parent_dies`](proof/e59_to_f07_parent.v#L59), [`lin3f28_entry.child_gap`](proof/f02_to_f02_last.v#L35)).
  - The tape lists the gaps in reverse order. Each positive index i contributes four zeros and the gap GK(k,i). A regular start leaves the gap of visit zero in the list as well. An irregular start leaves none, and its blanks join the final block of zeros ([`lin3e96_ind.at_death`](proof/e74_to_e96_ind.v#L124)). One loop reads the whole list and leaves the visits in increasing order ([`lin3e451_pairs.visit_loop`](proof/e21_to_e196_balance.v#L213)). What is left of the list from index i on is `leftFrom k i l`, for every reader. A visit takes two of its blocks ([`lin3e451_pairs.left_pair`](proof/e21_to_e196_balance.v#L229)).
  - A fresh register of M letters in front of q markers has a price Y, its value less the gap. It falls through the whole train as soon as Y is even and 15Y ≥ 8·4^q ([`lin3e22_fam.crosses`](proof/e22_to_e57_ev.v#L69), [`lin3e22_fam.fresh_cross`](proof/e22_to_e57_ev.v#L71)). No digit of Y is read. Behind the train it has the value (960·4^(M+q+1) − 480·4^q·Y + 256·16^q − 76)/15 ([`lin3e22_aend.exitV`](proof/e22_aend_to_aend.v#L42)). A merge and a shorter child end in the same way, so one statement gives the word, its value and the count for all three ([`one_fall.Shorter`](proof/one_fall.v#L299)).
    The stop, every visit of the counter and both even contacts are this one crossing with their own q, M and Y ([`lin3e69_stop.stop_crosses`](proof/e63_to_e72_lev.v#L437), [`lin3e22_stop.counter_all`](proof/e22_to_e57_ev.v#L155), [`lin3e76_num.offAll1`](proof/e72_to_e76_num.v#L140), [`lin3e72_climb.even_crosses`](proof/e72_climb_to_climb.v#L204)).
    Before its two contacts an even level takes one marker in front of a wide gap. That gap settles the word whatever it was, so only the offset must be even and far enough below zero ([`lin3e55_reent.climb_even`](proof/e22_to_e57_ev.v#L640)).
  - One marker, and the size is used up. A register of any index stands in front of one marker with an offset e, its gap less its life. It takes the marker, whatever its word is, uses up the longer word behind it and is fresh again at its old size. The block that it leaves and the rest of the gap follow from e and the index ([`one_marker.one_marker`](proof/one_marker.v#L37)). An even offset asks for 2 below the threshold, an odd one for the room of the landing.
    The round trips of an even level are this step ([`one_marker.comp1`](proof/one_marker.v#L101)), and so is the second marker of the even turn ([`lin3e55_reent.reent_run`](proof/e22_to_e57_ev.v#L692)). The child of an odd level takes it at the odd offset −53 − 178·Lp m ([`lin3e67_next.run_short`](proof/e25_to_e67_next.v#L329)).
  - After the first landing, each marker acts only on the numerical value and the remaining height ([`one_fall.step`](proof/one_fall.v#L111)).
    A merge and a shorter child are two readings of the same walk. At each marker the register takes the next price by one step, whatever its word is ([`one_fall.step`](proof/one_fall.v#L111)). The step asks only that the price is even and at least 2, and that the gap behind the marker is wide. A merge takes this step until the last k markers ([`one_fall.wide_train`](proof/one_fall.v#L209)). A child takes it until the price is negative, drops a marker there, and after its last drop falls through the rest like a merge ([`lin3xu9_cast.search`](proof/e702_to_xd9_head.v#L380), [`lin3xu9_cast.short_endG`](proof/e702_to_xd9_head.v#L485)).
    The only condition on the digits of the price is that it never comes close to zero ([`lin3xu2_seed.apart`](proof/e774_to_xu9_res.v#L241)). It is never 0 itself because it starts as 4 modulo 8 ([`lin3e774_clock.clear_of_zero`](proof/e774_to_xu9_res.v#L58)).
    The two head digits also follow the same search. Changing the head adds one modulus to the price, and this difference quadruples at each step. The quantity 15T − 8·4^n quadruples too, where T is the price and n the remaining height.
    The search leaves n markers and a negative price T. If n is still P,
    the balance identity gives the initial price plus the accumulated raises.
    Otherwise the last step bounds the overshoot by 8·4^n. On a strip
    the same bound holds even when no step is needed. The final price
    and height therefore come directly from the walk
    ([`lin3xu9_mark.last_small`](proof/e702_to_xd9_head.v#L297), [`lin3xu9_cast.enter`](proof/e702_to_xd9_head.v#L511)).
    Markers already on the left and markers encountered on this walk
    form one list. Its lower bound applies to every remaining marker
    when the train falls as a whole. Both entries leave a fresh register at its
    last size ([`lin3xu2_row.enter_fall`](proof/e726_to_xu2_inst.v#L233)), and one turn rewrites the row ([`lin3xu2_row.fall_turn`](proof/e726_to_xu2_inst.v#L257)). It is left to say what
    the register does with the fee: it builds a word there ([`lin3xu2_row.strip_turn`](proof/e726_to_xu2_inst.v#L287)) or falls through ([`lin3xu2_row.train_turn`](proof/e726_to_xu2_inst.v#L299)).
  - A register takes a marker behind an odd gap whatever its word is ([`landing.land`](proof/landing.v#L176)). With P letters, price Y and gap G, what counts is W = Y − (G mod 4), the part of the price that the gap leaves.
    If W ≡ 12 modulo 16, one digit written there is a 2 that needs a value of 8 per letter, so W ≥ 8P+1 is asked. Otherwise W ≥ 0 is enough: from a value of at least 0 a word settles without a carry ([`lin3c1_entry.one_carry`](proof/lin3c1_entry.v#L229)). The new price is 4Y+22−H, where H is the gap behind the marker.
    For a fresh register in front of the gap r this gives the contact at price r ([`landing.landing`](proof/landing.v#L210)), with W = AP+2−r−(r mod 4).
    No digit of r is read. Let T be a member of the residue class of W modulo 4^(h+1) that satisfies the bound and is smaller than the modulus. Then W ≥ T follows from the residue alone, since T is smaller than the modulus ([`lin3e108_end.residue_lands`](proof/e108_to_xv8_fall.v#L42)).
    The same holds at every size from h to P, because W changes by a multiple of the modulus from one size to the next.
    The first crossing and all later visits land this way. They differ only in T, and in which of the two bounds T has to meet:

    | where | T modulo 16 | bound asked | T is |
    |---|---|---|---|
    | the first crossing, at size P = PK(k) | 0 | 3P+1 | more than 50P |
    | the root later on, depth i = 0 | 8 | 3P+1 | about 3.5P |
    | i = 1 | 12 | 8P+1 | about 8.7P |
    | i ≥ 2 | 4 | 3P+1 | at least 21P |

    So only the depth i = 1 writes that digit 2, and it has the room for it. At the first crossing, 15T+32 = 320·4^k + 12·4^(h+1) ([`lin3e108_end.root_lands`](proof/e108_to_xv8_fall.v#L72)).
    At depth i, T is the target of that depth less 4 ([`lin3e269_high.target_room`](proof/e39_to_w48_pow.v#L292), [`lin3e269_high.target_16`](proof/e39_to_w48_pow.v#L298)). A tower may shift the target by any multiple of 16 that stays far below the modulus ([`lin3e270_complete.shifted_window`](proof/e270_land_to_land.v#L12)).
    A price past the size P drops to a smaller size first. Its class keeps the shortfall D out of the gaps between two sizes, so it always lands at the largest size K with 2L(K)+6 ≤ D ([`lin3e695_band.band_lands`](proof/e678_to_e695_band.v#L51)).
  - The same landing and merge cover the first visits in rows 2 and 3 and the later visits ([`lin3e227_place.place_under`](proof/e227_to_e373_lift.v#L63), [`lin3e368_carry.merge_placed`](proof/e227_to_e373_lift.v#L101)). A stripe costs the same whether it closes in a token of the walk or in the gap where the walk ends ([`lin3e221_place.lowerGap`](proof/e121_to_e202_path.v#L83)). At the opening the range 2j+2 ≤ i ≤ 12k and 5j ≤ 2i+1 ensures that the token covers the cost. Once that cost is covered, the upper bound on i drops out.
    Write m = i−2j. If 2m ≤ k, the residue of the price is known modulo 4^(k+12m+14), and because j ≤ 2m+1 the amount is smaller than half of that modulus. So the same argument gives the landing, with the larger modulus ([`lin3e509_window.sparse`](proof/lin3e509_window.v#L11)).
    If 2m > k, the price term vanishes in the ordinary window. In either case it suffices to bound the last outgoing token because the preceding ones are larger ([`lin3e509_window.lower_window`](proof/lin3e509_window.v#L39), [`lin3e221_cross.open_at`](proof/e227_to_e373_lift.v#L15)).
  - Every merge follows from its price alone ([`full_merge.full_merge`](proof/full_merge.v#L16)): if a contact at price x satisfies 15A ≤ 352X, where X = 4^P and A = 12P+16+4x, the register falls through the whole train in front of it at the usual cost. No digit of the price is read, and the head digit may be 0 or 1.
    At all but the last k ≈ P/2 markers the gaps are wide, and each gap settles the word whatever it was ([`one_fall.settle`](proof/one_fall.v#L86), [`one_fall.step`](proof/one_fall.v#L111)). By then the price is a multiple of a large power of 4, up to a small known amount. So it lies either well above the bank of the head digit or far below it, and then the register turns to the next bank first ([`one_fall.turn`](proof/one_fall.v#L134)). A price above the bank keeps the head digit at each of the last k markers, and then only length, value and gap of the word matter, not its letters ([`one_fall.low_step`](proof/one_fall.v#L173), [`one_fall.fall`](proof/one_fall.v#L228)).
    What stands behind the train is read once for each tail ([`one_fall.fall_long`](proof/one_fall.v#L317), [`one_fall.fall_short`](proof/one_fall.v#L333)). The new word settles in the first c blanks there, with c at most linear in the width. Its value and the gap both fall by c, so their difference and the token do not depend on c. A merge, a fresh register and every child end in this way.
    A head digit 0 counts as one more bank in the price. In its gap a register can go on to any later word, also on the next bank: its value less the gap stays the same ([`lin3zh_cross.jump_word`](proof/lin3zh_cross.v#L20)). So at a wide gap it settles on whichever bank the price asks for ([`one_fall.step`](proof/one_fall.v#L111)).
  - The child of a merge needs no window. The two openings and the later shifts only bound its value ([`lin3e492_band.narrow_test`](proof/e33_to_e509_amount.v#L291)).
    Both openings read one window ([`lin3i26_late.window_zero`](proof/lin3i26_late.v#L19)). It is the window of the root at its date zero, and its width is chosen there: k+7 at the smallest levels and k+94 above them ([`lin3ex6_wave.carried_window`](proof/ex6_to_ex6_wave.v#L154)).
    The window exists from level 3 on. The opening uses it from k = 4 on a regular level and from k = 5 on a line ([`lin3i26_late.late_opening`](proof/lin3i26_late.v#L92)).
    From the gap in which the first stripe of the root closes, the two openings are one theorem ([`lin3i26_late.late_opening`](proof/lin3i26_late.v#L92)). The stripe closes at row 12 on a regular level and at row 9 on a line ([`lin3i26_late.first_stripe`](proof/lin3i26_late.v#L46)).
    One cycle of three pairs brings the root to its ordinary state at date 0, with the bare rear in front instead of a row ([`lin3i26_late.date_zero`](proof/lin3i26_late.v#L60)).
    The rest is the ordinary visit at this date ([`lin3e526_join.visit_exit`](proof/e311_to_e525_entry.v#L107)): the register merges with the rear, crosses it, and comes back at date 1.
    The rear answers this first visit of the root as it answers a loose row at every later contact ([`lin3h13_start.contacts`](proof/e235_to_x75_room.v#L66)). The only premise about the rear is therefore the one that the later visits need anyway: a regular opening meets a train there, a line meets a frozen word.
    The ways to that row stay separate. The gap of a line ends inside the first train, and the register returns across two trains.
  - Each of the two words in an early pair already has a known width.
    Adding the two widths gives the room needed for the pair. Conserving that
    width through the transition accounts for the returned token
    ([`lin3e196_spill.first_room`](proof/e137_to_e293_walk.v#L70), [`lin3e356_width.early_width`](proof/e137_to_e293_walk.v#L299)).
  - The last paid label is the price of the merge ([`lin3e525_tick.cross_merge`](proof/e237_to_xx0_contact.v#L268)). With no preceding gaps,
    the labels reduce to the initial token, both at the first crossing and on later rows ([`lin3e224_cross.single`](proof/e221_to_e308_gate.v#L458)).
    The child that follows has value y = 4^P(32+128(d−b)) − 15P − 26 − b − 4c
    for the prices b, c of the fee and the price d of its own visit. If b ≤ d and all three are at most 4^P/4, then
    3 ≤ y ([`lin3e229_hit.hit_band`](proof/e225_to_e226_exit.v#L70)), and the formula gives 2y ≤ 5·4^(2P+4), which is more than the child law asks ([`lin3e526_child.route`](proof/e237_to_xx0_contact.v#L388), [`lin3e526_child.slotReady`](proof/e237_to_xx0_contact.v#L386)).
  - The register after a contact is described for every factor by one law ([`lin3zg_core.touch_core`](proof/e54_to_e90_res.v#L876)). It holds with a head digit and without: the head only moves whole scales between the two sums of the
    register ([`lin3e90_v1.head_string`](proof/e54_to_e90_res.v#L673)). A turn uses the head digit up, or makes one when there was none; a frozen word keeps it ([`lin3e126_frz2.frozen_t1_law`](proof/lin3e126_frz2.v#L103)).
    These results cover many kinds of object. Frozen V words and some others have proofs of their own.
  - How far a register gets is counted in one way on every kind of level. If a register passes an object of length n, then n is at most 16 times the loss of its value plus the growth of a potential that depends only on the
    register's size, head and kind ([`lin3f79_pot.Law`](proof/e131_to_f79_base.v#L18)). Such steps add up ([`lin3f79_base.StepOKL_trans`](proof/e131_to_f79_base.v#L79)). What a step reads is a word ([`lin3e107_cfold.isWord`](proof/e93_to_e191_boundary.v#L82)), so its cells are counted once, on the finished run ([`lin3f79_base.step_run`](proof/e131_to_f79_base.v#L95)), and each of them keeps the bound on the cells passed so far ([`lin3e758_meter.meter`](proof/e84_to_e734_frozen.v#L106), [`lin3e758_meter.meter_move`](proof/e84_to_e734_frozen.v#L112)).
  - What a register does with a slot of a row has one form, with the head digit as a parameter: 0 on the child, 1 on the other levels ([`lin3xu3_core.readFrom`](proof/f80_to_xv9_deep.v#L100)).
    The register is measured by its width there, from the last turn of the route to the contact row. In widths every front grows by the same amount: one cell for a marker, two for the end of a train, and the head digit takes no part.
    A slot ends in one unit of the size of a fee, and the residue of the unit tells whether an older word follows ([`lin3ya4_miss1.slotOK`](proof/h95_to_xx3_read.v#L35)).
    A unit without a word is deep, at least 2·4^(4P+8), because the next merge takes a word out of it. A bare gap has 64·4^P + 4 more, which pays for the crossing.
    Every visit without a call keeps these bounds. They need no fact about the row ([`lin3w12_rowg.slot_next`](proof/ex4_to_xp0_read.v#L23)), and they give the visit its room ([`lin3w12_rowg.slot_room`](proof/ex4_to_xp0_read.v#L37)).
    A register can reach it on every front. The first marker brings FV back to FE, and the exit front depends only on what stands then, F1 or FE ([`lin3ya4_miss1.bothRead`](proof/h95_to_xx3_read.v#L56)). It reads saved markers in front of the slot, one cell for each, and asks nothing of their last digits ([`lin3ya4_miss1.both_markers`](proof/h95_to_xx3_read.v#L75)).
    One theorem reads every such slot, for both digits and all fronts, at the bottom of the root too ([`lin3ya4_miss1.slot_both`](proof/h95_to_xx3_read.v#L107)).
    A visit owes no exact growth for the slot it leaves, only an exit front and a growth between P+3 and 4P+13 ([`lin3ya4_miss1.visitRead`](proof/h95_to_xx3_read.v#L86)).
    Whatever the visit was, the slot ends in one unit and then the optional older word. The reading of a unit names the front, the growth and the last digit it leaves ([`lin3exi_bottom.unitRead`](proof/exi_to_xx3_fit.v#L33)).
    One law adds the word behind every unit: a gap, one train, two trains, or a fallen tape with a short word ([`lin3ya4_miss1.unit_word`](proof/h95_to_xx3_read.v#L91)).
  - At the end of a train, let n be the remaining height and T the price. Each extra modulus from the head digit cancels its charge in the final value.
    Thus E = 12 − 32·afterValue(n,T) depends only on n and T. The two banks in the price of the fresh register cancel the head of the shorter one ([`lin3e775_bill.short_exit`](proof/e774_to_xu9_res.v#L117)).
    For a word of size p, the two readers use L(p−1) and L(p), where L(i) = 1+4+⋯+4^i. Write R for the chosen value.
    The train and word cost E + 8R + 8 together. Including the four cells at the boundary, the fee keeps its residue modulo four.
    Paying for the largest R covers both ways of reading every shorter word
    ([`lin3xu9_price.paid_gap`](proof/e702_to_xd9_head.v#L655), [`lin3xx3_fit.paid_side`](proof/exi_to_xx3_fit.v#L154)).
  - With factor λ and offset κ the mass of x is (λ−1)x+κ. At visit u, marker j multiplies the starting mass by (4λ−3)^j λ^(u−j).
    The i-th factor has at least 8·2^i trailing base-four zeroes ([`lin3e579_speed.scale_fours`](proof/e39_to_w48_pow.v#L216)).
    At visit v ≥ u every retained marker j ≤ ⌊u/2⌋ has at least u−⌊u/2⌋ plain steps.
    When the resulting power of four fills the window, the mass vanishes there ([`lin3e695_turn.marked_age`](proof/e110_to_e766_turn.v#L33)).
    In this window mass equals (λ−1)(x−c) for the fixed residue c. Since λ−1 is odd,
    a·mass+(λ−1)y vanishes exactly when a(x−c)+y does ([`lin3e516_digit.centered`](proof/lin3e516_digit.v#L9)).
    The bound on the cuts in the table also holds for the root, so its markers fill the window in the
    same way ([`lin3xw7_top.calendar`](proof/exv_to_exv_dates.v#L124), [`lin3xw4_res.tier_ready`](proof/xe2_to_xy4_adic.v#L39)).
    The mass multiplier increases with both indices. The last price therefore bounds all the current markers and those retained from the previous visit
    ([`lin3e587_inside.fund_inside`](proof/e445_to_i49_final.v#L45), [`lin3ex6u_c_h50_bridge.rect_fund`](proof/e415_to_e415_join.v#L33)).
    The root sends its first call by the rule of every ready row ([`lin3e566_weight.start_mass`](proof/e270_to_e615_leaf.v#L273)), so the mass of
    row two comes from the opening mass of the root ([`lin3h42_mass.clock_mass`](proof/h42_to_xg2_three.v#L13)).
  - Each child takes its first price at marker 1 of visit 4. This multiplies the mass by (4λ−3)λ³ before the change of scale.
    The ordinary stack and the line use the same recurrence with different starting masses. No exact value of a mass is needed above the root:
    each entry brings a congruence and an upper bound, and both pass to the next entry ([`lin3e648_mark.all_funded`](proof/e573_to_e601_four.v#L45)).
    Use one coefficient B for every entry of the table, starting with the root at i = 0. For a mass M at a window of width h the invariant is
    M + (λ−1)(87+30·4^k)B ≡ 0 modulo 4^(h+1). The balance of the opening gives it for the root at date zero, where B has
    17 or 15 trailing base-four zeroes ([`lin3ex6_wave.carried_first`](proof/ex6_to_ex6_wave.v#L218)).
    Each step of the table multiplies B by (4λ−3)λ³ times the gain on the parent. The gain accounts for the change in λ−1
    ([`lin3ex6_wave.factor_mod`](proof/ex6_to_ex6_wave.v#L59), [`lin3ex6_wave.carried_up`](proof/ex6_to_ex6_wave.v#L194), [`lin3e648_mark.all_funded`](proof/e573_to_e601_four.v#L45)).
    Within a row the same multiplier advances B and M.
    Each check takes the mass at the current position, independently of the parent’s cut
    ([`lin3ex6_wave.carried_ok`](proof/ex6_to_ex6_wave.v#L179)).
  - The inward walk uses a fixed number of visits to row two. Put d = k−4 and B = 13·4^d−4.
    Substitution gives P0K(k) ≥ 150B+2k+601+36d, with equality at levels four and five.
    The difference is 38(4^d−1−3d)/3 ([`lin3e641_seed.budget_size`](proof/e311_to_e525_entry.v#L410)).
    The opening asks for the root dates through 4B+12 ([`lin3e641_seed.covers_root`](proof/e311_to_e525_entry.v#L421), [`lin3e623_top.ten_visits`](proof/e573_to_e601_four.v#L319)).
  - The cut of every row above the root is bounded by its deadline, which comes from the cut of the entry
    below. So the price of the root is the only one that is bounded from below. For either opening and k ≥ 4
    the cut C of the root satisfies 50 ≤ C and C + 3 < 55·4^(k−4). The root makes ⌊(C−9)/4⌋ calls.
    At level five C = 209 and there are 50 calls
    ([`lin3h70_root.origin_age`](proof/e445_to_i49_final.v#L387), [`lin3xw7_top.calendar`](proof/exv_to_exv_dates.v#L124)).
  - The starting price of the root bounds the cuts of all entries from below. At most every second visit
    has the marked factor 4λ−3, so allow a factor 3λ for every visit. At the root three visits cost
    less than 113 bits, and the root pays for 13·4^(k−3) − 4 visits, which is 48 at level four
    ([`lin3e641_seed.covers_root`](proof/e311_to_e525_entry.v#L421)). Starting the next row costs at most twelve such factors after dividing
    by the row scales. A further visit costs at most four more because 3λ′ ≤ (3λ)^4. A budget through 4t+12
    therefore covers t upstairs ([`lin3e641_cost.child_start`](proof/e270_to_e615_leaf.v#L785), [`lin3e641_cost.price_transfer`](proof/e270_to_e615_leaf.v#L808)).
  - The cut of an entry is a date that it cannot pay, or its deadline. It is paid through
    [`lin3e641_seed.bound_age`](proof/e311_to_e525_entry.v#L403) a, with a rows above it, and its deadline is later than that, since
    its caller has the same bound. So its cut is 13·4^a − 3 or later, the root included
    ([`lin3xw7_top.calendar`](proof/exv_to_exv_dates.v#L124), [`lin3xw7_clock.dateOK`](proof/f57_to_xw7_clock.v#L55)). For the root and the ordinary rows this is at least 49, which suffices
    for all the marks left by earlier visits ([`lin3xw7_clock.elapsed`](proof/f57_to_xw7_clock.v#L61)). The same budget pays for every earlier visit
    ([`lin3e641_rate.child_covers`](proof/e445_to_i49_final.v#L104), [`lin3e648_mark.prefix`](proof/e573_to_e601_four.v#L34)).
  - For an entry with d rows between it and the contact row put F = 4^d. Its cut u satisfies
    52F ≤ u+3 < 55F. Both bounds pass to the next deadline since
    ⌊(u−9)/4⌋ + 3 = ⌊(u+3)/4⌋ for u ≥ 9. For d = 0 the cut is 49, 50 or 51, and the contact
    row has the cut 10, on either stack ([`lin3xw7_top.calendar`](proof/exv_to_exv_dates.v#L124)).

  - While a register reads, the proof keeps a margin for it ([`lin3e714_reserve.margin`](proof/e134_to_i06_rear.v#L148)). Its size depends on the register's kind, the scale X, its size q and a parameter r.
    The margin includes a multiple of X and a fraction of the width of the register's range. This width is 2·4^q without a head digit and 4·4^q with one ([`lin3e111_marg.zl`](proof/e111_conv_to_int.v#L21)).
    The fraction is the average of 1/r and 1/2^29 ([`lin3xs6_rel.dn`](proof/e134_to_i06_rear.v#L17), [`lin3xs6_rel.nu`](proof/e134_to_i06_rear.v#L18)). It stays at least 1/2^30, however many rows there are.
    A reading costs at most 104q + 456 ([`lin3e111_marg.BQ`](proof/e111_conv_to_int.v#L22)), and the margin covers that for every q ([`lin3xs6_rel.boundsF`](proof/e134_to_i06_rear.v#L110)): a short row costs less than the multiple of X,
    and the range of a long one is far larger than its cost. No row needs a minimum length. For the rows of a level the cost is quadratic in the exponent of the scale, far below the scale itself ([`lin3e707_cost.fine_cost`](proof/lin3e707_cost.v#L10)).
    Increasing r by one releases exactly 1/(2r(r+1)) of that width to pay for changing scale ([`lin3xs6_rel.margin_change`](proof/e134_to_i06_rear.v#L100)).
    In a row the reserve is the size P of the row itself ([`lin3e714_reserve.sized`](proof/e134_to_i06_rear.v#L159)), so no statement about rows carries a number for it. A larger r is always allowed ([`lin3xs6_rel.weaken`](proof/e134_to_i06_rear.v#L136)), and P(P+1)·256 ≤ 4^⌊P/8⌋,
    so a register goes from a row of size P to one of size Q when its size is at least Q + ⌊P/8⌋ ([`lin3e714_reserve.next_size`](proof/e134_to_i06_rear.v#L162)). Only a route still counts r by hand: it raises it once, from 128 to 129, with a constant room of 34 cells ([`lin3e714_reserve.lift_reserve`](proof/e134_to_i06_rear.v#L150)). The single steps of a reading,
    a marker, an end and a turn at a gap, are the rows of one table ([`lin3e126_read.reads`](proof/e126_to_e402_gate.v#L24)), and one theorem gives the run and the margin behind every row, for every r >= 1 and every X >= 256 ([`lin3e714_read.read_margin`](proof/e134_to_i06_rear.v#L294)). A whole train keeps the margin when each gap pays the fee of the residue before it ([`lin3e714_step.train_margin`](proof/e134_to_i06_rear.v#L413)); a frozen word is put together from them.
    The six contacts with a frozen word are rows of the same form ([`lin3e131_frzt1.contact`](proof/lin3e131_frzt1.v#L16)). Set d = zl − I, the signed distance from the register to its upper edge.
    Before paying for the room used, five contacts reflect the register, giving 2d−4, 2d−28, (d+5)/2, (d+10)/2 and (d+13)/2.
    If a new digit is needed it is 0 when this value is not negative and 1 otherwise.
    At the even K1 contact the head digits stay the same. The register value before subtracting the room cost is 4I+5.
    The landing, the price and the margin of any row ([`lin3f79_train.next_cost`](proof/e131_to_f79_base.v#L123), [`lin3e714_read.next_margin`](proof/e134_to_i06_rear.v#L281)) serve the words and the contacts.
    The residue after a contact also depends on the gap, so it is a hypothesis ([`lin3e131_frzt1.contactResidue`](proof/lin3e131_frzt1.v#L28), [`lin3e734_hold.frozen_any`](proof/e134_to_i06_rear.v#L447)).
    Every reading of a frozen word is such a contact, the train that it leaves and the gap behind ([`lin3v04_frozen.read_frozen`](proof/e478_to_e478_gen.v#L175)). The older word of a level, of size 2P+3,
    is read from any front by one law ([`lin3v23_word.older_word`](proof/e724_to_xv5_poly.v#L124)): F1 leads to FV and the other two lead to F1, and the gap less the debit of the row gives the residue.
    KE accepts every residue and K1 the odd ones. On KV the residues 1 and 3 are two rows, because the first leaves a train that is one marker shorter; no other front asks which odd residue it is.
    The debits of two rows differ by nothing or by 8·4^(2P+3), so one price serves every front ([`lin3v23_word.price_paid`](proof/e724_to_xv5_poly.v#L170)).
  - The margin law ends where a register stands at an end of its range, or where a number of visits, and not a register, is wanted. These places
    know a value exactly, or more closely than a margin does:
    - *The first two pieces of a line.* The headless registers fall through the lower end, and the blanks left over fix the next one, which starts
      in the lowest 1/60 of its range ([`lin3e196_born.open_pair`](proof/e137_to_e293_walk.v#L145), [`lin3e196_born.collision`](proof/e137_to_e293_walk.v#L126), [`lin3e197_turn.one_descent`](proof/e136_to_e608_balance.v#L372)).
    - *The parent's saved word.* The stack holds its value digit by digit. Behind [`lin3e204_normal.resume_word`](proof/e137_to_e293_walk.v#L258) only bounds are used.
    - *The end of a level.* The last register is computed from the count of the visits ([`lin3e74_cyc.visit_price`](proof/e74_to_e76_ev.v#L91), [`lin3e112_join.wake_join`](proof/e112_to_e216_room.v#L67)), because its sign decides between a fold and a child, and at an
      even level it lies as close as 1/8192 of the range to zero ([`lin3e109_alt.level_ratio`](proof/e109_to_e112_eb.v#L30)).
    - *The first two markers of the child.* It starts in the upper quarter of its range, and only 1/4096 of the range is known to be free above it, too little for a margin. Bounds are enough
      ([`lin3e123_ea.eb_start`](proof/e122_to_i44_rear.v#L75), [`lin3e714_step.mark_K1`](proof/e134_to_i06_rear.v#L366)), and behind the second marker it has a margin ([`lin3f10_entry.child_entry`](proof/e122_to_i44_rear.v#L248)).
    - *The death of the child's parent.* The value is known between a fifth and the whole of the range ([`lin3e112_eb.child_room`](proof/e109_to_e112_eb.v#L73)). Its place in the range
      would allow a margin, but here the child lives and ends inside the contact, and the general law of a contact would need the length of all that the child leaves.
      The law of this one contact counts the cells directly ([`lin3f07_parent.parent_dies`](proof/e59_to_f07_parent.v#L59)). The next start needs of the counter only its residue modulo four and a wide range, not the value ([`lin3e121_lev.eb_far`](proof/e112_to_e216_room.v#L143)), and of the gap only an interval ([`lin3f28_entry.child_gap`](proof/f02_to_f02_last.v#L35)).
      A step does not give that residue: two markers with the gaps 0, 4 or 1, 0 take a register to the same register, and their lengths differ by 3.
    - *The last register before a pinch.* Its value may lie anywhere from 12q up to the top of its range ([`lin3e140_val.small_end`](proof/e101_to_i18_meter.v#L89)), so it dies by the law
      for a known value ([`lin3e140_dth.death_pinch`](proof/e101_to_i18_meter.v#L27)). Only bounds and the residue of its gap go on ([`lin3e453_pinch.pinch_one`](proof/e453_to_e453_pinch.v#L16)).
    - *The rungs.* The touched word drops through its sizes at the lower end, and the blanks of each rung are computed from what is left of its value
      ([`lin3w58_desc.small_life`](proof/v07_to_xw2_touch.v#L79), [`lin3xw2_touch.ladder_walk`](proof/v07_to_xw2_touch.v#L306), [`lin3xw8_fold.rung_first`](proof/xw8_to_xx5_room.v#L38)).
    - *Merges and hidden children.* At every marker the distance of the price from its balance grows fourfold, and sixteenfold against the size of the rest of the train, so no margin lasts. The start needs one sharp bound and the parity
      ([`one_fall.long_fall`](proof/one_fall.v#L353), [`lin3e16_lives.child_lives`](proof/lin3e16_lives.v#L104)).
    - *The rows.* A token is the exact balance of a pair, because the sum over a turn decides how many visits a row gets
      ([`lin3e205_arrival.pair`](proof/e197_to_e356_size.v#L49), [`lin3e483_join.first_placement`](proof/e206_to_e618_low.v#L523), [`lin3e220_merge.paid_register`](proof/e210_to_e690_price.v#L151), [`lin3e233_word.odd_register`](proof/e225_to_e226_exit.v#L202)). When the register leaves the row, only an interval is kept
      ([`lin3e306_contact.looseStop`](proof/e306_to_e534_residue.v#L56), [`lin3e529_install.turnStop`](proof/e53_to_e231_rear.v#L120)).
    - *The amount after the last sweep.* It is given up to 4u+6 cells, u the length of the register ([`lin3v11_rear.terminal`](proof/v06_to_x47_face.v#L23)), as the common law for an end on blank tape gives it ([`lin3e136_fs.blank_end`](proof/e52_to_e52_e2.v#L57)). The reader needs less.
  - To read one whole word there is one rule for both head digits ([`lin3x04_series.word_readX`](proof/e708_to_v21_tight.v#L86)), because the width is counted without the head digit.
    The register's walk over the whole words of a trail is one induction for both head digits ([`lin3x04_series.words_walk`](proof/e708_to_v21_tight.v#L127)); what stands behind the last whole word is read after it.
  - At an even date the slot of a row ends in a fee, at the root as in every other row ([`lin3zg_free.slot_fee`](proof/xy2_to_xz1_pass.v#L98)).
    That it is one unit is known for every slot. Beyond this a visit asks one thing: at date u, a fee in front of an older word is the train cost of
    the prices at u−2 and u−1 ([`lin3xv7_root.slotPrice`](proof/e768_to_ya5_kstop.v#L126)). For these early prices
    one estimate gives the exact cost, its residue 1 modulo four and
    the bounds 4^P to 4^(2P+6) ([`lin3e722_place.train_band`](proof/e556_to_i44_tape.v#L402)).
    It follows from the same gap estimate as for a single placement
    ([`lin3e722_place.gain_band`](proof/e556_to_i44_tape.v#L391)). The token left after contact has leading
    term 1024X³·(22528X − 3840x − 960 + 3840b) after scaling by 15,
    where X = 4^P. The remaining terms are nonnegative. Thus
    60x + 255 ≤ 352X suffices to leave at least 4096X² cells
    ([`lin3e724_tok.token_poly`](proof/e556_to_i44_tape.v#L445)). Either form pays for the turn
    ([`lin3xv7_root.end_enough`](proof/e768_to_ya5_kstop.v#L137)).
    The turn of an unpaid row has four cases ([`lin3zg_free.unpaid_turn`](proof/xy2_to_xz1_pass.v#L189)). In the first the register loses no size, and the visit is that of a
    paid row: a death in the slot at an odd date, a merge at an even one ([`lin3zg_free.quiet_given`](proof/xy2_to_xz1_pass.v#L172)). In the other three it loses sizes. On a strip
    it still passes the rest of the train and freezes in the gap behind it ([`lin3xu2_row.strip_turn`](proof/e726_to_xu2_inst.v#L287)). Beyond all strips it dies between the
    markers of the train ([`lin3xu2_row.train_turn`](proof/e726_to_xu2_inst.v#L299)). Above AP at an odd date, and from 8.67X on at an even one, it loses the sizes in front of the slot marker
    and dies in the first gap behind it ([`lin3zg_free.lean_given`](proof/xy2_to_xz1_pass.v#L112)). At a slot with a fee these two deaths
    leave two trains, its own and what is left of the old one, and one law reads them ([`lin3xx3_read.two_trains`](proof/h95_to_xx3_read.v#L153)).
    For the strip test at price y put A = 12P + 16 + 4y.
    For 352X < 15A and y < 8.67X, one proof covers both sides of AP ([`lin3zg_free.fall_given`](proof/xy2_to_xz1_pass.v#L125)):
    above AP only the entrance moves, by one marker. Up to 15A ≤ 512X the word falls on the first strip whose
    upper edge reaches the price ([`lin3xu2_core.strip_at`](proof/e702_to_xd9_head.v#L208)); the digits of y keep it off the last edge, so
    the strip is at most P−f ([`lin3xy4_cell.strip_of`](proof/lin3xy4_cell.v#L66)). Above 512X the whole train falls.
    On a strip the label L = KR(P) − 3y + 6 before the search obeys 4L + 3A = 128X + 24.
    Thus 352X < 15A < 512X puts L between 6X + 6 and 15X + 6.
    The search adds at most 3X. All later labels are bounded by the
    remaining register sizes. The weaker price bound y ≤ 9X suffices even
    for the fall beyond all strips ([`lin3xu9_mark.label_bounds`](proof/e702_to_xd9_head.v#L325)).
    Both entries leave the same suffix of markers. The upper one has
    a single marker already on the stack ([`lin3xu9_visit.finish_visit`](proof/f80_to_xv9_deep.v#L114)).
    Both readers use the same suffix and the same exit front.
    What such a register leaves is markers and then a word, and one law reads both, with an older word behind them if there is one
    ([`lin3xw8b_read.word_behind`](proof/lin3xw8b_read.v#L60), [`lin3xw3_fall.fall_slot`](proof/e768_to_ya5_kstop.v#L225)). The rest of the fee behind the word pays for it ([`lin3xw3_fall.fall_pays`](proof/e768_to_ya5_kstop.v#L236)), or it
    stands on a rung. A rung is needed on strip 0 only, in front of an older word ([`lin3xy4_cell.strip_read`](proof/lin3xy4_cell.v#L78)).
    On the way to a frozen word, each dropped marker delays entry by one and shortens the remaining payment by one. Both fronts can therefore read the word by subtracting their own cost from the same remainder ([`lin3xx3_fit.direct_word`](proof/exi_to_xx3_fit.v#L123)). For this the level counts as a row of size PK k with the floor 4^(P0K k) ([`lin3ya5_price.level_floor`](proof/xv3_to_ya5_walk.v#L48)); the pair's word and its second train are then read by the laws of the rows ([`lin3xx3_fit.direct_word`](proof/exi_to_xx3_fit.v#L123), [`lin3xx3_read.payment`](proof/h95_to_xx3_read.v#L141)). Behind the markers a row and a block read the same way, directly or from the exceptional rung, and then an older word if one waits ([`lin3xw8b_read.word_read`](proof/lin3xw8b_read.v#L26)). The two differ only in the walk over the markers ([`lin3xx3_fit.marks_unit`](proof/exi_to_xx3_fit.v#L107), [`lin3xs8_wcore.wide_finish`](proof/f01_to_xw2_walk.v#L21)).
    Whether the word behind the pair can be read is the same condition as for a row, with last digit 3 instead of 1 ([`lin3xw8b_num.readyB`](proof/f80_to_xv9_deep.v#L242)), and it fails only on the same thin set.
    The amount of the pair is a multiple of a high power of two, so the rest behind the word is a small number modulo that power and misses the set ([`lin3xx5_core.edge_core`](proof/xu9_to_ya5_site.v#L367)).
  - A price y ≤ AP at an odd date, or with 15A ≤ 352X at a date 2 mod 4, leaves the slot that a paid row has one date later.
    The slot asks two things of the last price only, the bound AP and the last digit 3 ([`lin3w12_rowg.slot_next`](proof/ex4_to_xp0_read.v#L23), [`lin3zg_free.quiet_slot`](proof/xy2_to_xz1_pass.v#L159)).
    So the slots of paid rows and of these unpaid turns are one statement.
  - At an unpaid visit above AP, the price exclusion gives a deficit D of at least 8L_f from the toll.
    At landing, size K must exceed f. The six-gap markers then have size at least 4^f,
    as does the inserted gap 3D+12. Requiring that much in the remainder G−4D−12
    both pays for the descent and lets either head read the resulting tape.
    One proof covers every position above AP with this much room, including both parities
    at the root ([`lin3xx4_read.lean_visit`](proof/xx3_to_yb1_mslot.v#L225)). The existing slot conditions bound G directly
    for a bare gap. A saved word alone uses the lower bound on the middle payment.
    When there is a separate fee, 100y ≥ 867X gives enough room in the six-gap marker.
    The same argument applies at the root and every higher row ([`lin3xx4_read.gap_fits`](proof/xx3_to_yb1_mslot.v#L205)).
  - At a slot where the two frozen words share a fee, both readers must avoid narrow intervals.
    The reader entering behind KE starts at rung 2P+2. The one behind K1 starts one rung lower.
    On rung n both need 8Lₙ−6P−4, so a single test on the remainder of the fee suffices
    ([`lin3xy4_cell.clearFee`](proof/lin3xy4_cell.v#L25)). Write b, c, y for the prices at dates u−2, u−1, u.
    Set X = 4^P and A = 12P + 16 + 4y. For 24X < A and 15A ≤ 472X, the train cost
    minus four and the cost of the short visit is exactly
    1024X² − 128X(y−b) − 32X + b + 4c + 9P + 14 ([`lin3xy4_rest.rest_form`](proof/xy4_to_xz6_num.v#L274)).
    The same elapsed time bound gives the required low digits at all three dates
    ([`lin3zg_free.free_at`](proof/xy2_to_xz1_pass.v#L205)).
    One spacing argument excludes the intervals here and the narrow window above 15A = 512X.
    Their centers have the form C = 5·4^m or 8·4^m. For a power of two D, either D divides 4C
    or C ≤ 3D/4. A nonzero multiple of D at distance strictly less than D/4 from C must therefore equal C
    ([`lin3xz3_num.power_hit`](proof/xy4_to_xz6_num.v#L33)). At the fee the multiple lies strictly below C, and above 512X
    the residues modulo three differ.
    In that last case both the raised price and the length of the train contain 160·4^q,
    where q is the size of the remaining train. Cancelling it proves that the amount left
    covers 4^f, the floor used for reading. The same bounds justify the walk and the read
    ([`lin3xx3_deep.deep_numbers`](proof/xx3_to_yb1_mslot.v#L35)).
  - If the ordinary mass stays below threshold, the price is within the ceiling on both stacks.
    Combining this lower bound with the deadline argument gives the cuts for
    both stacks ([`lin3xw7_top.calendar`](proof/exv_to_exv_dates.v#L124)).
    The bound extends to the contact row, where it gives 10. On the first line the two
    rows have the cuts 49 and 10, so it suffices to pay through 48 and 9
    ([`lin3e623_top.budgets`](proof/e573_to_e601_four.v#L207)).
  - Both starting positions use one comparison of the mass at marker zero with the root limit.
    Scaling by 1 for the ordinary start and 16,336 for the line brings the prices into the same
    units ([`lin3w23_marker.root_cap`](proof/e726_to_xu2_inst.v#L88), [`lin3w23_marker.marker_mass`](proof/e726_to_xu2_inst.v#L101)). The charge just before the last turn gives a bound
    of 30 times the limit, enough to keep the marker at or below AP on the last turn
    ([`lin3w23_marker.kept`](proof/e726_to_xu2_inst.v#L119)). When the fourth pair merges in full,
    a bound of 256 times the limit controls marker zero’s excess over the toll on the next turn
    ([`lin3w23_marker.fee_cap`](proof/e726_to_xu2_inst.v#L126)). One scaling lemma serves both origins ([`lin3e699_guard.first_scale`](proof/e270_to_e615_leaf.v#L761)).
  - The row index determines its width, multiplier and offset. On the inward walk,
    u visits to a child require 4u+9 visits to its parent. Counting back from ten at the top,
    the schedule gives 13·4^a − 3 visits to a row with a rows above it, counting the contact row
    ([`lin3e641_seed.bound_exact`](proof/e311_to_e525_entry.v#L406), [`lin3h53_stack.layersAt`](proof/e415_to_e415_join.v#L116)).
    The first funded call supplies the mass of row two ([`lin3e648_mark.inward`](proof/e573_to_e601_four.v#L61), [`lin3e623_top.row_paid`](proof/e573_to_e601_four.v#L200)).
    The first two blocks determine the next row’s opening amount
    ([`lin3h42_mass.clock_mass`](proof/h42_to_xg2_three.v#L13)). This gives the same inward induction for both paths.
    The price test then pays for each visit before the cut ([`lin3xz1_state.table`](proof/xy2_to_xz1_pass.v#L246)).
  - One step in a child row takes four steps in its parent. The first three are ordinary steps. The fourth carries the child's result up one row.
    The slot after each step follows from the price of the visit and the slot before it ([`lin3e525_tick.nextSlot`](proof/e237_to_xx0_contact.v#L291)).
    One visit is a walk from the tape behind the old markers to the tape behind the rewritten ones ([`lin3e675_drop.rowTurn`](proof/e318_to_i23_rows.v#L272)). It needs only the size of the row, the input and
    the saved prices. A last price from the toll on becomes a fee ([`lin3e675_drop.toll_turn`](proof/e318_to_i23_rows.v#L290)), one that fits the slot merges into it ([`lin3e675_drop.quiet_turn`](proof/e318_to_i23_rows.v#L325)), and one below the toll drops to a
    smaller size at which it lands ([`lin3e675_drop.lean_turn`](proof/e318_to_i23_rows.v#L310)). No entry of the table, no window and no residue enters these three. A price that falls through several sizes takes its turn in the same form, on a strip ([`lin3xu2_row.strip_turn`](proof/e726_to_xu2_inst.v#L287)) or beyond all strips ([`lin3xu2_row.train_turn`](proof/e726_to_xu2_inst.v#L299)); these two ask for the window of the price.
    A prepared row fixes the amount sent to the child and the slot that takes its result
    ([`lin3e558_action.carries`](proof/e558_to_e583_call.v#L13)). The same slot handles a visit, an exit or a walk.
    Paid and unpaid rows meet the same condition for this call ([`lin3e526_child.readyRow`](proof/e237_to_xx0_contact.v#L393)).
    An ordinary ascent is a carry that leaves the suffix unchanged.
    Both use the same walk through the callers ([`lin3e673_carry.parent_up`](proof/e558_to_e583_call.v#L46)).
    Once the parent can execute a visit and handle each payment,
    the child can do the same ([`lin3e636_base.parent_service`](proof/e235_to_x75_room.v#L204)).
    The root supplies this argument at the first call
    ([`lin3e623_top.ten_visits`](proof/e573_to_e601_four.v#L319)).
  - Every row runs to its deadline. If the cut is earlier than the
    deadline, the machine takes at least one step. At level k ≥ 5 the
    deadline of the first row above the root is m+1, where m is the root’s last call. The traversal treats
    this row like every other entry of the table ([`lin3xz1_pass.marks`](proof/xy2_to_xz1_pass.v#L482)).
    The caller goes on on the tape that the rows above it have left ([`lin3xz1_state.resume`](proof/xy2_to_xz1_pass.v#L267), [`lin3xz1_pass.tower`](proof/xy2_to_xz1_pass.v#L567)).
  - Both starts read the amount at visit q from the same indices as the free row ([`lin3h15_e504_hist.due`](proof/e495_to_e498_short.v#L16), [`lin3h05_origin.atDateO`](proof/e494_to_h10_route.v#L59)).
    The root compares its mass at marker ⌊q/2⌋ directly with its ceiling
    ([`lin3e648_root.mass`](proof/e573_to_e601_four.v#L74), [`lin3e648_root.limit`](proof/e573_to_e601_four.v#L79)). Each visit multiplies the mass by at least λ₂.
    The first date over the ceiling is C ([`lin3h68_root.root_date`](proof/e445_to_i49_final.v#L288)). The cut of the root is C, or C+1 after a call at C.
    Up to its last turn the root always has tape space for the next walk. Let q₀ = ⌊(k−4+2·origin)/8⌋ be the date
    from which the price window is full ([`lin3h05_origin.first_dateO`](proof/e494_to_h10_route.v#L58); it is 0 at levels 4 and 5). Before q₀ we have
    k+2·origin > 8q+11, so the numbers of the level leave far more room than needed. From q₀ on every turn before the last
    is paid, and a paid turn leaves the space. This holds from level four on ([`lin3e699_close.root_walker`](proof/e556_to_i44_tape.v#L674)).
    On the last turn T the charge has reached 2^P0K(k), at less than 36 bits a turn ([`lin3e699_bound.turn_date`](proof/e445_to_i49_final.v#L176)). One date before C the root is
    still within its ceiling, and it gains almost 37 bits a date ([`lin3h68_root.root_date`](proof/e445_to_i49_final.v#L288)). The two charges start at most 40 bits apart (34 at levels 4 and 5), and
    C is at least 50. Hence C ≤ T at every level and on both starts, and a root with C = T is far enough past its ceiling to pay
    the toll ([`lin3xw9_base.root_dates`](proof/exv_to_exv_dates.v#L17)).
  - At the same turn the regular charge is 16,336 times the charge on the line. Each turn multiplies both by 68,317,413,376.
    The same factor separates the prices of the two roots. It is 13 to 14 bits, and the estimates of C and T carry it along,
    so they hold for both starts ([`lin3e699_bound.seed_bits`](proof/e445_to_i49_final.v#L156)). The search for the first unpaid date is the same for C and T ([`lin3e653_find.first_unpaid`](proof/e270_to_e615_leaf.v#L709)).
    Passing the turn before T gives 35T+2k+94 < P0K(k) ([`lin3e700_space.turn_room`](proof/e445_to_i49_final.v#L193)).
    This one bound leaves four more turns after any exit from the crossing on both starts ([`lin3e700_space.turn_limit`](proof/e445_to_i49_final.v#L199), [`lin3e700_space.space_turnsO`](proof/e445_to_i49_final.v#L207)).
  - At visit Q the last retained marker m satisfies 2m ≤ Q. Therefore every retained marker j has j ≤ d at its own date d = Q−j. This one inequality puts all the writes and the possible merge in the range of the same price test ([`lin3ex6u_c_h50_bridge.rect_fund`](proof/e415_to_e415_join.v#L33)). One comparison in the visit and marker indices serves the root and every other row ([`lin3e555_order.gain_order`](proof/e495_to_e498_short.v#L95)).
  - Across a row, one step toward a higher marker index multiplies its price by at most four. On the next visit each old price increases by a factor of at least sixteen.
    Thus when a marker exceeds AP, the first such index moves left by at least two on the next visit, stopping at zero ([`lin3e652_bound.advance_money`](proof/e318_to_i23_rows.v#L359), [`lin3e663_drift.next_bar`](proof/e318_to_i23_rows.v#L394)).
    The boundary stays inside the prefix whose residues have already been checked. The same argument works if the check was made a visit earlier ([`lin3e716_iter.keep_later`](proof/e556_to_i44_tape.v#L85)).
    These scans use a stronger lower bound on growth, λ ≥ 50 ([`lin3e669_origin.turn_rate`](proof/e445_to_i49_final.v#L137)). At that rate, crossing the ceiling guarantees the toll at the same marker one visit later ([`lin3e766_growth.next_toll`](proof/e556_to_i44_tape.v#L155)). Neither the scan nor the slot reader needs the row index.
    The return uses one bound at the last visit. The price at marker zero is at most the toll plus 64·4^P ([`lin3f27_link.feeBound`](proof/e556_to_i44_tape.v#L254)). Marker zero only grows from turn to turn, so this bounds the fee of every earlier turn ([`lin3xy0_link.fees`](proof/e764_to_ya6_gone.v#L159)). A turn leaves a block of markers, one train with its payment, and the saved markers that it did not touch. The block and the train are read by the law that also reads a new slot ([`lin3f23_read.block_unit`](proof/e724_to_xv5_poly.v#L75)), here at the size of the row itself. So every turn is read in the same way from every front, whether or not a marker survives it ([`lin3xy0_turn.turn_read`](proof/e764_to_ya6_gone.v#L70)). The turn itself has the same condition: prices only grow, so if the markers of this visit cost at most AP each, their gaps were large enough ([`lin3e669_scan.walked_at`](proof/c5_to_xv5_slot.v#L87), [`lin3xy0_turn.turn_walk`](proof/e764_to_ya6_gone.v#L26)). The turns are read from the last one back ([`lin3xy0_link.rewind`](proof/e764_to_ya6_gone.v#L166)).
  - Let C be the cut of the root for either start. The root is read as the row over the balance of its opening, with the same dates ([`lin3root_row.clock`](proof/e415_to_e415_join.v#L86)).
    From the date C on, all markers through ⌊C/2⌋ have the required residue, so the root is a ready row in the ordinary sense ([`lin3xw4_res.tier_ready`](proof/xe2_to_xy4_adic.v#L39)). At C its half-row marker has passed the ceiling ([`lin3e648_root.over`](proof/e573_to_e601_four.v#L84)).
    The ordinary law for a row past its ceiling then gives every later turn ([`lin3e766_growth.restart_visits`](proof/e556_to_i44_tape.v#L162)).
    A ready row whose half-row marker pays the toll keeps turning with the markers of half its length ([`lin3e771_retry.paid_keep`](proof/e450_to_xw2_fold.v#L20)). This one rule serves the root and the rows above.
  - At every level the root returns as an ordinary row ([`lin3root_stop.over_contact`](proof/xv5_to_yb1_mroot.v#L34)): it is one more row under the stack, and its deadline is the last turn. The last turn may be the cut C itself, provided the row pays there on its half-row marker ⌊C/2⌋. This happens at level 4, where both are 50. A price at the toll keeps the slot. Any other price places a new one.
    In both cases the walk arrives in front of the rear ([`lin3xz1_pass.row_walk`](proof/xy2_to_xz1_pass.v#L407)), each later date changes the rear by one turn ([`lin3xy0_link.slot_turns`](proof/e764_to_ya6_gone.v#L219)), and a register of either head digit crosses it with growth
    (j+1−C)(P+3) + ⌊C/2⌋ + 3P + 10 at most ([`lin3xy0_link.read_row`](proof/e764_to_ya6_gone.v#L190)).
    The way over the root's last turn does not look at the rear: whatever the root leaves at the date q, the route leads to that rear, or to the rear one turn later ([`lin3xs4_stop.leadsTo`](proof/e768_to_ya5_kstop.v#L91)), and a reader of the rear takes the register over it ([`lin3xt6_route.reaches_step`](proof/lin3xt6_route.v#L21)). Only the reader knows which rows are there.
    This growth comes from one law about the slot that an ordinary row leaves behind. The rows above the root use the same law and the same reader ([`lin3xy0_link.slotLaw`](proof/e764_to_ya6_gone.v#L154), [`lin3xy0_link.read_slot`](proof/e764_to_ya6_gone.v#L225)). At the root the register comes from the free row, one or two cells wider; from row to row the width is handed on. Only the front FV asks for the last digit 3 ([`lin3f27_link.standsAt`](proof/e556_to_i44_tape.v#L211)).
  - A trail starts in one of two ways, regular or irregular, and the laws on its free row take that as a parameter: one step of the row by a walk through its labels, and the shift of the row by one place
    ([`lin3e525_relay.walk_out`](proof/e311_to_e525_entry.v#L56), [`lin3e610_shift.shift_roomO`](proof/e311_to_e525_entry.v#L30)). When the head is refused a turn in front of a pair, one theorem gives the finished trail for both starts and any number of turns behind it ([`lin3h94_pass.trail_pass`](proof/e708_to_v21_tight.v#L321)).
  - All that the turn of an unpaid row uses is one list of facts ([`lin3zg_free.freeRow`](proof/xy2_to_xz1_pass.v#L31)), which
    follow from the bound on the cuts on both stacks ([`lin3xy2_rows.free`](proof/xy2_to_xz1_pass.v#L371)).
    Its price and the parity of its cut decide between three turns, and each ends in the same statement:
    the new slot, the turn that made it and its reading ([`lin3zg_free.placed`](proof/xy2_to_xz1_pass.v#L45)).
    At a cut divisible by four the price is too high for a call, which leaves the fall and the drop.
    The visit is proved with the rows behind the slot left as a variable ([`lin3zg_free.placement`](proof/xy2_to_xz1_pass.v#L42), [`lin3xz1_state.resume`](proof/xy2_to_xz1_pass.v#L267)).

  - The walk back over the root and then the rows above it has one proof for no row (level 4), one row (level 5), two rows (level 6) and longer stacks ([`lin3root_stop.over_contact`](proof/xv5_to_yb1_mroot.v#L34)).
    Each row preserves the lower bound on the height of the returning register ([`lin3xv4_link.stackRead`](proof/f80_to_xv9_deep.v#L257)).
    One theorem goes from the tenth visit over the contact row for both origins, either head digit and every depth ([`lin3root_stop.over_contact`](proof/xv5_to_yb1_mroot.v#L34)). The levels differ on this way only in the route that reads the exposed register ([`lin3xs4_stop.route_of`](proof/e768_to_ya5_kstop.v#L100), [`lin3ze1_cover.level_contact`](proof/xz1_to_ze1_level.v#L17)). A pinch, a fold and a line then take the same step to the tenth visit of the next level ([`lin3ze1_cover.level_step`](proof/xz1_to_ze1_level.v#L33)).
    The size budget is also one statement: the route bounds the register, and the rows above the root spend at most the allowance of the last call, which is at most fifteen contact widths ([`lin3yb1_own.route_room`](proof/x32_to_yb1_grow5.v#L36), [`lin3yb1_own.last_credit`](proof/x32_to_yb1_grow5.v#L18)).
    Read the register and the rear at the last date on every path ([`lin3xs4_stop.finalVisit`](proof/e768_to_ya5_kstop.v#L94)).
    One size law holds from level 4 on, whichever turn is the last: a date of the root costs four turns of the register and adds P+3 cells to it, which is the width of four turns less one cell, so the turns left at the end and four for each date since C are the turns at C. They lie between 2F+1 and 3F for F = 4^(k−2) ([`lin3w11_size.visits`](proof/ex4_to_xp0_read.v#L81), [`lin3w11_size.cost`](proof/ex4_to_xp0_read.v#L112)). At level 4 they are 33, the lower bound exactly.
    The two origins differ by at most one pair and one turn. Each root visit costs four ordinary turns less one cell. Counting those turns together gives a single bound for the ending width and the available space on either route ([`lin3w11_size.visits`](proof/ex4_to_xp0_read.v#L81), [`lin3w11_size.cost`](proof/ex4_to_xp0_read.v#L112)). Write T for the contact size and P for the width at the root.
    Behind the root the height is at least 2T + P/2 + 8, which is 2T + 4·P0K + 16. A route
    starts more than one turn wide, and that turn and the one beyond 2F give the P/2. This lets
    every later row use the same lower bound, regardless of the last date
    ([`lin3w11_size.cost`](proof/ex4_to_xp0_read.v#L112), [`lin3v19_hbot.baseH`](proof/e768_to_ya5_kstop.v#L17)).
  - When the price at the cut C is above AP (about 8·4^P) and below the toll, the turn drops the head below the last marker, ⌊C/2⌋. At a lower price the slot, a strip or a sold gap pays.
    These are the cases of an unpaid ordinary row. The root's cut C and the tested marker ⌊C/2⌋ are those of its row ([`lin3root_row.clock`](proof/e415_to_e415_join.v#L86)). One theorem therefore gives the slot left behind, and how either register reads it ([`lin3zg_free.unpaid_turn`](proof/xy2_to_xz1_pass.v#L189)).
    The root supplies its cut, its funded prefix and its price at C, like every row ([`lin3xz1_state.table`](proof/xy2_to_xz1_pass.v#L246)).
    The root needs no separate argument for either origin.
    If the marker ⌊C/2⌋ pays, the ordinary row keeps its slot. One theorem covers both prices ([`lin3xy2_rows.choose`](proof/xy2_to_xz1_pass.v#L382)).
- **Up to the start of level 3** ([`lin3z08_st.blank_start3`](proof/lin3z08_st.v#L18)). One step is repeated 7,873,939 times from the blank tape ([`lin3z08_st.run3`](proof/lin3z08_st.v#L16)). The same step makes the two evaluated runs of level 2, in 39,037 and 37,360 repetitions ([`lin3e56_memo.run_seed`](proof/e25_to_e67_next.v#L57)).
  A step takes the first of four shortcuts that applies ([`lin3zh_step.step`](proof/lin3zh_step.v#L23)).
  At a register it crosses the markers in front ([`lin3zh_train.train_sound`](proof/lin3zh_train.v#L119)), or falls through all its levels if the gap is wide enough and else turns as often as the gap pays for ([`lin3z09_fd.turn_sound`](proof/c4_to_z09_eng.v#L55)), or turns once ([`lin3s10_lm.try_round_sound`](proof/b2_to_d1_level2.v#L276)).
  Elsewhere the machine makes one step or crosses one run of equal cells ([`lin3b2_rle.macroAt_sound`](proof/b2_to_s3_walk.v#L175)).
  A tape is a list of runs, that is (symbol, count) pairs. The far end is recorded in this form too ([`lin3e25_far2.Xfar`](proof/e56_to_e84_odd.v#L206)). It is the frozen word of size 3,836 in front of blank tape ([`lin3zl3_start.far_word`](proof/zl3_start_to_rear.v#L28)).
  Each shortcut follows the machine rules, so any number of steps does ([`lin3zh_step.steps_ok`](proof/lin3zh_step.v#L42)). When none applies, the tape stays as it is.
  The evaluator reads a register's counter, digits and ending together with the remaining tape on each side ([`lin3s10_lm.readV`](proof/b2_to_d1_level2.v#L206)). A successful read describes the register for any two continuations ([`lin3s10_lm.mklmv_den`](proof/b2_to_d1_level2.v#L208)).
  On either side of a finite description, the rest of the tape is either blank or still unknown. A step can draw extra zeros only from a blank continuation ([`lin3b2_rle.macroAt_sound`](proof/b2_to_s3_walk.v#L175)). The same principle fixes how much room a gap supplies ([`lin3b2_sim.take_gap_spec`](proof/lin3b2_sim.v#L54)). So one step serves the blank tape on the right of the start and the unknown tape on the right of a run of level 2.
  To read a register at position ρ, save enough low digits of 3ρ+1 to pay for the correction to the high word. Each high letter costs at most four. With that reserve, the remaining digits give the ordinary letters directly ([`lin3z09_word.high_block`](proof/lin3z09_word.v#L111)). The same reader extracts a window of digits ([`lin3z09_word.lowDigits_eq`](proof/lin3z09_word.v#L99)). If a long run of zeros leaves the low index close to either endpoint, count from that end. Its distance grows by at most one per letter ([`lin3z09_word.endWord_eq`](proof/lin3z09_word.v#L142)).
  The fall is the general one ([`lin3z09_fd.fall_sound`](proof/c4_to_z09_eng.v#L32)): a register with n on its counter loses one level ([`lin3e12_fall.drop_O`](proof/e12_to_e12_place.v#L50)), and the fresh register behind it falls to the end ([`lin3e12_fall.free_fall`](proof/e12_to_e12_place.v#L168)). The register s of size p+1 with c cells needs 3s + 8L + 4p + 21 − c blanks, where L is [`lin3b1_jump.LpN`](proof/lin3b1_jump.v#L207) p. The evaluator checks this once and writes the train that is left. A register that does not fall turns k times at once ([`lin3s10_lm.jump_sound`](proof/b2_to_d1_level2.v#L255)).
  One rule crosses a marker, for the start and for the general fall: a register whose price is the value of a word that fits lands on that word and has one digit more behind the marker ([`lin3zh_cross.cross_marker`](proof/lin3zh_cross.v#L59)). The start uses it with small numbers. Let a be 1 if the register ends in `t1` and 0 if it ends in `tE`, and add 4 + 4a to the value of its word to get X. A block after a gap of G zeros lowers X by G + 4a + 2. The register reaches the block with a word of value T = X − (G + 4a + 2). The contact adds one digit, and the next X is 4T. The number of cells passed grows by the same G + 4a + 2 ([`lin3zh_train.block_ok`](proof/lin3zh_train.v#L82)). At `t1` the contact has already used four zeros of the next gap, which is why a appears. The head digit plays no part. The evaluator therefore follows only the width, X and the cell count from block to block, and writes the word once at the end ([`lin3zh_train.train_sound`](proof/lin3zh_train.v#L119)). A register shows its X through its index, which the test of its marks computes anyway ([`lin3zh_train.wordValue_ok`](proof/lin3zh_train.v#L22)).
  Let a register of width P visit the gap G. The digits of the block that it leaves have twice the weight 2G + 6P + 18, and the block takes G + 7P + 21 cells ([`lin3e451_pairs.list_push`](proof/e21_to_e196_balance.v#L156)). Nothing else of the row of visits matters. The value and the token of the child between two blocks therefore depend on the two gaps alone: the value comes from the law of the child, and the token from the count of all cells ([`lin3e92_inv.pair_turn`](proof/e89_to_e701_range.v#L48)).
  The last twelve base-four digits of T decide whether a register can take the value T. A bound on the digit sum protects the digits above them ([`lin3s7_child.fits_ok`](proof/c1_to_s8_bor.v#L28)).
  A sweep moves a zero, a one, a pair or a merged digit onto its stack. Prove once that a property preserved by those four moves holds when the sweep ends or turns ([`lin3t_round.sweepE_preserves`](proof/r_to_t_count.v#L231)). The same induction now gives the execution, arithmetic, size and bottom of the stack. An ordinary round starts with a 3 on the stack. The child sweep uses the same continuation with an empty stack ([`lin3t_round.rest`](proof/r_to_t_count.v#L188)).
  A successful partial sweep ends the general sweep on the same stack ([`lin3s_frame.psweep_end`](proof/s_frame_to_shed.v#L17)). This also proves that each stack entry is at least two. The run of a child is one statement ([`lin3e16_child.Child`](proof/lin3e16_child.v#L40)): the register reaches width 2P+3, and its new index and its gain of units follow from its value and the gap by two linear laws. It falls through the train behind the parent like a merge ([`one_fall.fall_short`](proof/one_fall.v#L333)). What the parent costs is never negative ([`lin3e16_child.U16_nonneg`](proof/lin3e16_child.v#L30)), so a gap that pays the total also pays each part.
  Coq checks that the last state is the start of level 3 ([`lin3e25_far2.start3`](proof/e56_to_e84_odd.v#L210)). After this point no part of the run is evaluated.
  During a walk, keep the first two zeros on the right of the head. Popping a stack entry t inserts t−2 zeros and three ones immediately after them ([`lin3s3_ret.walk_return`](proof/b2_to_d1_level2.v#L353)). This gives one return rule for a short walk, a packed stack and a walk written symbolically. Two entries of sizes 2 and 3+m therefore make a gap of m+1 zeros and a block of six ones ([`lin3d26_walk.returned_dstk`](proof/d18_to_d26_hand.v#L143)). Even the last entry of the stack uses this rule. The head then turns at the left edge using 220 of the zeros there ([`lin3d38_level0.leftend_ret_frame`](proof/lin3d38_level0.v#L16)).
  In a register scan the first coordinate of the stack value has the parity of the last input digit. After a nonempty scan ends, the top entry is a bit. Thus every even final digit leaves a zero there ([`lin3e90_pair.preP_core`](proof/e54_to_e90_res.v#L319)).

  A contact can leave digits that are too large for letters. The passes that repair them are counted by two facts ([`lin3e90_inv.scan`](proof/lin3e90_inv.v#L104)). A pass that turns reads nothing and takes 3 off the digit sum. A pass that reads changes the sum by at most 1, leaves no digit above 2, and moves the part at the right end that is in place two digits to the left: a carry leaves its 2 two places to the left of the digit that was too large. So at most half the digits' number of passes read, and after any contact in the proof 3q+8 passes are enough for a register of q letters ([`lin3e90_pair.passes`](proof/e54_to_e90_res.v#L516), [`lin3e90_pair.gnorm`](proof/e54_to_e90_res.v#L440)). Every law of a contact uses this one linear bound.
  A family of registers has three parameters ([`lin3b1_jump.fam`](proof/lin3b1_jump.v#L129)): whether the index is even or odd, the level P that fixes the length of the word, and the ending. The ending is either a last digit 0 in front of a given tail, or the last low digit kept in the tail itself. One round law lowers the index by one ([`lin3k_phi.reg_step`](proof/lin3k_phi.v#L455)), and one end law gives the tape after index 0 ([`lin3k_phi.reg_end`](proof/lin3k_phi.v#L469)). The proof files write FE and FO for the even and odd families with a given tail, FVE and FVO for the other ending.
  An index is only an address. In the odd family it stands for a head digit h and a word whose value is linear in the index ([`lin3e82_word.code_reg`](proof/lin3e82_word.v#L53), [`lin3e82_word.ew_blk`](proof/lin3e82_word.v#L55)), and everything after the opening speaks of the register itself: head, size, value less the gap, and count.
  A fresh register has the head digit 0 and one word for each size ([`lin3e82_word.fresh_word`](proof/lin3e82_word.v#L67)).
  A register round either reads four zeros or clears a frozen symbol. A round that reads can leave at most one more frozen symbol. With m reads still to make and f frozen symbols, 2m+f decreases in either case. This locates a stopping place after the requested reads and any pending free rounds ([`lin3e93_hd0.seek_reads`](proof/e54_to_e90_res.v#L710)). The head digit supplies room for one carry ([`lin3e88_law.runs_word`](proof/e54_to_e90_res.v#L79)). The value alone says how many carries there are ([`lin3c1_entry.itw_law`](proof/lin3c1_entry.v#L158)). A word of any letters is a word of the register after at most one round for each letter ([`lin3e88_law.word_settles`](proof/e54_to_e90_res.v#L101)). Behind a contact a few digits can be too large for a letter. More rounds bring them back to letters, and one of them may travel left through the whole word ([`lin3e90_pair.gnorm`](proof/e54_to_e90_res.v#L440)).
  On an ordinary register with empty tail, let I be the word value minus the gap.
  A marker followed by h zeros changes I to 4I + 4 − h. The ending Db has two
  markers separated by one zero, with a final one left over. The two changes
  give 16I + 16. One induction reads both the train and its ending
  ([`lin3e98_train.db_train`](proof/e51_to_z07_low.v#L50)). When a frozen register wakes, the next marker
  can read the word directly. Count the cells once from the start of the wake
  through the marker ([`lin3e106_cons.after_marker`](proof/e98_to_e106_ev.v#L113)).
  A fresh word and an upper contact start the same collision. Subtract
  the gap from the value of a word of length q to obtain V. For positive V,
  the last two bits of the gap determine a carry and the final pair.
  The stack stores a word of length q+1 and value 4V+4
  ([`lin3e55_aoff.push`](proof/e29_to_e55_aoff.v#L30), [`lin3e196_born.collision`](proof/e137_to_e293_walk.v#L126)).
  A train and a marker both expose four zeros followed by a gap.
  This opens the first pair ([`lin3e196_born.open_pair`](proof/e137_to_e293_walk.v#L145)). Every later pair
  is read by the general turn of a pair. Its position has a word,
  and the fee of the pair gives the value of that word ([`lin3e205_arrival.pair`](proof/e197_to_e356_size.v#L49)).
  The odd head at Dv already carries the required reading and gap.
  Both arrivals can run the second train directly from that head and
  use the same return ([`lin3h04_return.return_pair`](proof/c5_to_c5_start.v#L20)). The register starts with a
  margin of about 1/6 of its range on both sides and in the lower half. Each train with the word and the gap behind it is one step
  that keeps both ([`lin3e366_drop.train_step`](proof/e478_to_e478_gen.v#L79)), and behind the second one the register freezes ([`lin3e366_drop.train_return`](proof/e478_to_e478_gen.v#L135)). So after the second train the value is at least 3·4^z and at most 32·4^z.
  This covers the final fee and leaves a counter of at least 3·4^z.
  On the return to the parent the two leading cells leave exactly 6·Lp(p)
  zeros before the train. This is also the gap in the return from a child.
  Adding to a gap increases the mass and decreases the reading by the
  same amount. On an even block the reading differs from its potential
  by −4q−8, independently of the index. At a merge the block index ρ
  therefore determines the debt and
  the counter. With a shortfall the next train reads the current block
  directly ([`lin3e213_contact.scene_holds`](proof/e210_to_e690_price.v#L53)). With enough to pay for overflow,
  the overflow calculation starts at ρ and leaves exactly the counter
  predicted by the gain ([`lin3e220_choice.overflow_merge`](proof/e210_to_e690_price.v#L225)).
  With an empty head, the register KE freezes directly into the word WOv ([`lin3e136_fs.gap_end`](proof/e52_to_e52_e2.v#L36)).
  A blank tail can supply precisely the gap that step requires.
  The first packet freezes by the usual rule for an empty head. At width
  q = PbK(ka) the last word contributes q cells. The first charge is
  strength(ka,i) + 3·P0K(ka) + 7 ([`lin3e196_born.open_pair`](proof/e137_to_e293_walk.v#L145)).
  The next register stands at the very end of its range, so its value is followed exactly: 16q+24 blanks pay for the
  marker ([`lin3e136_ev.exact_mark`](proof/e136_to_e608_balance.v#L307)), and the others join the gap. The remaining word needs just its block
  index, width and price ([`lin3e136_gap.canon_gap`](proof/e136_to_e608_balance.v#L49)).
  The first four blocks start an ordinary cycle at i = 4 and j = 1.
  The first merge makes the exponents admissible and the last gives the upper
  bound for the climb. The child law asks for no more, here and at
  every later merge ([`lin3e492_band.narrow_test`](proof/e33_to_e509_amount.v#L291), [`lin3e492_up.tested_ascent`](proof/e227_to_e373_lift.v#L173)).
  The width q = PK(k) is a multiple of four and the first remainder is
  one modulo four, so the head shifts by exactly six. Put x = 4^q
  and write r, s, t for the remainders at (i+2,j+1), (i+4,j+1), (i+6,j+2).
  The return and the bill share their quadratic and mixed terms.
  Subtracting gives Y = 128x(t−r)+32x−15q−r−26−4s for every child test.
  The same formula gives 100x ≤ Y and both the ordinary and sharp upper bounds
  ([`lin3e703_bound.test_limits`](proof/e33_to_e509_amount.v#L203)).
  Behind this descent bounds are enough. The register that it starts has a value between a half and 9/16 of its range, crosses the
  train p−1, …, 1 with a margin of a fifth and stands in front of the next gap ([`lin3h17_parent.first_exit`](proof/e197_to_e356_size.v#L261), [`lin3h17_parent.line_exit`](proof/e197_to_e356_size.v#L340)). It dies there on a
  regular line. The parent then starts in the middle of its range as well, reads the gap in its frame and one marker, and dies in
  the gap behind ([`lin3h17_parent.back_to_parent`](proof/e197_to_e356_size.v#L303)).
  Across all three registers, a train using b blanks changes the reading
  from V to V−b and the counter from B to B+b. At closure b cancels
  from both the counter and the gap. The same charge
  V + 4^(q+1) + 8·Lp(q−1) + 8 works for all three
  ([`lin3e136_ev.settle`](proof/e136_to_e608_balance.v#L291)). A register with a margin pays at most 12·4^q ([`lin3e366_drop.register_dies`](proof/e478_to_e478_gen.v#L91)).
  The first amount is exact at every index i. With p = P0K(k), F = 4^(p+2),
  gap G = GK(k,i), and gap increment d = dK(k), its numerator is
  fee15(i) + 10F + 285G + 15d + 90p + 515. The division
  by 15 is exact because F ≡ 1 modulo 3 and F² ≡ 1 modulo 15
  ([`lin3e83_law.tok15`](proof/e83_to_e105_model.v#L24), [`lin3e89_tokj.tok1_15`](proof/e89_to_e493_accept.v#L39)). When a pair is popped,
  its child leaves a position s and a remainder n. Only the token 6+3s+n
  and the fee of s are ever used, and both follow from the balance of the
  pair, without the digits of s. So one statement holds at every index of
  the train, the last included ([`lin3e92_inv.pair_turn`](proof/e89_to_e701_range.v#L48)). The pinch uses
  it for its last pair and reads its final gap off the same token
  ([`lin3e452_place.zero_pair`](proof/e122_to_i44_rear.v#L168), [`lin3e140_gap.last_token`](proof/e101_to_i18_meter.v#L178)).
  Two indices later the gap is 256G + 17d. Substitution gives the same
  second token from either starting rule ([`lin3e89_tokj.tok2_alg`](proof/e89_to_e493_accept.v#L52)).
  Let r(i,j) be the landing gap and T(i,j) the token. At each next
  marker r(i+2,j+1) = T(i,j) − 6 + 4r(i+2,j) − KR. This recurrence
  determines every gap after the first landing. Induct on the number of
  tokens, for an arbitrary side behind the head. The walk over the token
  x puts x−2 zeros and six ones before this side
  ([`lin3e13_turn.walk_labels`](proof/d0_to_e18_cycle.v#L49)). The shorter walk gives the previous landing.
  The recurrence pays for the next one
  ([`lin3e494_follow.next_gap`](proof/e210_to_e690_price.v#L333), [`lin3e494_follow.follow_blocks`](proof/e210_to_e690_price.v#L347)).
  Since T(i+2,j+1) = 4T(i+2,j) − 3T(i,j) decreases strictly with j,
  T(i,j) > T(i+2,j) > T(i+2,j+1). A lower bound on the outgoing
  token therefore covers the incoming token as well. At a stop it is
  enough to check the token bound at the last token ([`lin3e368_origin.slot`](proof/e227_to_e373_lift.v#L122)).
  For gap g, the tape shows a one followed by g+2 zeros and a suffix.
  After a return g = m+3. After a placement g = 6·Lp(P) and the train
  begins the suffix.
  The same argument reads both tapes ([`lin3h94_placed.slot_trailO`](proof/e20_to_xh4_ser.v#L126)).
  Whether the incoming gap G comes from a returned walk or a new token,
  placing the next token T leaves w satisfying 3w = 3G + 20 − 4T
  ([`lin3e221_place.place_reading`](proof/e121_to_e202_path.v#L116)). The price bounds keep both remainders
  nonnegative whenever the exponent is nonnegative. The next gap formula
  holds even on the first cycle, whether or not the next crossing is enabled
  ([`lin3e221_blocks.rem_nonneg`](proof/e210_to_e690_price.v#L263), [`lin3e222_pair.cycle_exact_at`](proof/e221_to_e308_gate.v#L98)).
  For a regular width n put X = 4ⁿ. The two constants in the merge bill
  have a common leading term L = 4096X² + 5760nX. After multiplying by 15,
  the even constant is L + 7680X − 120n − 436 and the odd constant is
  L + 7840X + 45n + 154 ([`lin3e38_lvk.PE_exact`](proof/e37_to_e127_toti.v#L148), [`lin3e38_lvk.OG_exact`](proof/e37_to_e127_toti.v#L161)).
  At n = PK(k) this gives 4096X² ≤ 15g, g ≤ 2048X² and g ≡ 3 mod 4 for
  the gap g before pair four. The prices of the two intermediate remainders
  give g as an affine function of the amount at the start of the turn
  ([`lin3f14_gap.cycle_band`](proof/lin3f14_gap.v#L35), [`lin3xx5_rest.produced_form`](proof/lin3xx5_rest.v#L29)).
  The same list of blocks works on both sides of the first date, at every
  date: the list left of it starts at the index sixteen above that of the visit
  ([`lin3e368_origin.relayIndex`](proof/e227_to_e373_lift.v#L145), [`lin3e526_path.freeLeftO`](proof/e488_to_e607_rise.v#L41)).
  An ascent joins two consecutive carries. The first sets the gap and the
  second supplies the register. The incoming remainder determines both
  the saved token and the register charge. This gives one balance law
  before the first date, on later turns and at a full fourth merge
  ([`lin3e224_rear.data_at`](proof/e221_to_e308_gate.v#L352), [`lin3e224_rear.balance_at`](proof/e221_to_e308_gate.v#L377)).
  In all three cases the first token must pay for the next placement.
  At both ordinary carries and full fourth merges the final remainder
  gives the same price ceiling and fixes the low digit of the returned
  gap. The ordinary bound on that remainder also gives a lower bound
  on the gap ([`lin3f16_price.child_price`](proof/e450_to_xw2_fold.v#L166), [`lin3f16_price.carried_token`](proof/e450_to_xw2_fold.v#L193)).
  For the table estimates the resulting charge is exact too, with
  320h = H0 ([`lin3e105_model.token_exact`](proof/e83_to_e105_model.v#L113), [`lin3e109_num.prices`](proof/lin3e109_num.v#L72)).
  Both openings read the next pair and go on with the same register, of
  which only its margin and its half are used ([`lin3e359_cross.opening`](proof/e197_to_e356_size.v#L163)).
  The first descent of a line runs over a KV train and costs at most
  24·4^q. Its register comes from the first descent with a margin of a fifth, takes the blanks in front of the
  frozen word into its gap ([`lin3h80_last.take_blanks`](proof/e242_to_f44_endv.v#L265)), wakes the word and dies by the general laws ([`lin3e203_force.irregular_run`](proof/e203_force_to_force.v#L16)). Both descents of the line give their
  rear gaps directly ([`lin3h03_start.irr_started`](proof/e209_to_zq_tail.v#L27)).
  Of the gap gd that the death leaves in front of the frozen word, the
  start of a line needs only gd = 2 mod 4 and gd ≤ 140000·x^3 with
  x = 4^p, p the size of the level ([`lin3e200_size.last_gap`](proof/e112_to_e216_room.v#L169)).
  For opening depth z the first descent and the return cost at most 24
  and 40 times 4^z ([`lin3i26_open.prepare`](proof/c5_to_c5_start.v#L105)). The contact with the frozen
  word costs at most 64·4^e for the exit size e, like every contact at
  that height, and never adds to the gap ([`lin3i26_open.opened`](proof/c5_to_c5_start.v#L131)).
  Start the first pair at i = 4 on a regular level and i = 5 on a line.
  Both leave an ordinary placement with no earlier token on this stripe.
  At the next landing j = 2 and m = i + 2 − 2j is 2 or 3.
  There the price is known modulo a larger power of four, and that is
  enough ([`lin3e509_window.lower_window`](proof/lin3e509_window.v#L39)). Both openings therefore use the same
  merge. The first ordinary cycle pays for the climb. On a line, its
  exact debt and mass start the two rear trains ([`lin3e483_join.first_placement`](proof/e206_to_e618_low.v#L523),
  [`lin3e494_cycle.early_cycle`](proof/e494_to_h10_route.v#L13)). The same three pairs work on later
  circuits ([`lin3e369_cycle.three_pairs`](proof/e227_to_e373_lift.v#L231)). Index each pair by its
  position i and require 4(i+2)+2k+8 ≤ PbK(k). The early estimates and
  the later crossing test supply the same landing and merge conditions
  ([`lin3e221_cross.early_merge`](proof/e227_to_e373_lift.v#L21), [`lin3e221_cross.late_cross`](proof/e227_to_e373_lift.v#L28)).
  Index the shift by its destination date Q and set b = indexO(o,Q).
  The first pair places the incoming token at b+8. The remaining three
  pairs give the same form of ascent at every date, including Q = 0
  ([`lin3e610_place.shift_return_word`](proof/e488_to_e607_rise.v#L78)).
  With incoming token v the pair leaves token amount(i). Before the train
  closes the gap satisfies 15g = 15(v − 2 − room_at(i)) − fee15(i)
  ([`lin3e484_pre.wipe_at`](proof/e210_to_e690_price.v#L298)). This holds for every pair of the list that fits
  in front of the register. The next pair has exactly the short gap remT(i + 2, 2).
  Every line therefore uses the same two pairs and the same return
  ([`lin3e451_pairs.left_pair`](proof/e21_to_e196_balance.v#L229), [`lin3i26_open.prepare`](proof/c5_to_c5_start.v#L105)).
  For a V register of length q at a gap g of two or three, a marker, Db and Dd add a = 0, 1 and 2 pairs respectively. Each contact takes four cells and leaves every digit but one in place, so q+g+4 passes bring the register back into form ([`lin3e90_endv.withinV`](proof/e90_endv_to_endv.v#L57)). The whole operation therefore fits in 4 + 4(q+g+4) + 12(q+a) cells. This one bound also guarantees the initial stack requirement ([`lin3e90_endv.contactV`](proof/e90_endv_to_endv.v#L89)). A contact that leaves the head digits in place needs only the digits behind it, and one theorem brings them back into form ([`lin3e90_mark.kept`](proof/e54_to_e90_res.v#L530)). On the side t1 a gap of two in front of an object only moves one unit on the stack, so a contact computed without that gap holds with it as well ([`lin3e90_endw.even_touch`](proof/e54_to_e90_res.v#L614)). For example, the marker has one law at the residues 1 and 3 ([`lin3e90_endw.marker_t1_odd`](proof/e54_to_e90_res.v#L630)).
  In an ordinary register or a V register, shedding a level with s rounds left spends 3s+12 cells plus the change in the length of the register, including its ending ([`lin3s3_vdesc.shed_balance`](proof/r2_to_r6_sym.v#L14)). The two final rounds contribute three cells each. The word they shed is six cells longer than the word that restarts the register.
  In the odd family, the credit at index s plus the number of occupied cells equals the size at index zero plus 3s ([`lin3d14_kappa.odd_cells`](proof/lin3d14_kappa.v#L134)). Expressing this sum in terms of the initial size at the next level gives the credit just before and just after shedding ([`lin3d14_kappa.odd_balance`](proof/lin3d14_kappa.v#L145)).
  The table uses one threshold T(q) = 2q + 2 + SW(q), where SW is the digit sum of the block at the top of the register (`Tthr`). The slope constant of a level is 3T+2 ([`lin3d25_window.cA_Tthr`](proof/d25_to_s5_absorb.v#L18)). A turn costs 2^(2q+3) + T(q) − T(q+1), so the threshold terms cancel at intermediate levels. The fall through all levels costs 2L_q + 4 − T(q) ([`lin3d25_window.Kd_Tthr`](proof/d25_to_s5_absorb.v#L23)). With what the fresh register itself uses this is the toll of the size, 8L_q − 2q − 2 minus the cells of the word of the fresh register ([`lin3e35_cst.toll_gen`](proof/e35_to_e702_origin.v#L46)).
  All three endings therefore have the same descent down to the last level ([`lin3e12_fall.dies`](proof/e12_to_e12_place.v#L102)). The last level determines where the return starts. From there each pair on the stack gives the same six ones and a gap ([`lin3e12_fall.next_pair`](proof/e12_to_e12_place.v#L137)). A register that opens a frozen word one pair further on finds the fresh register one size smaller there ([`lin3c1_entry.next_open`](proof/lin3c1_entry.v#L282)). It leaves the first gap three cells shorter and spends the first round separately, within the same budget ([`lin3e51_vb.second_life`](proof/e51_to_e107_sweep.v#L14)).

  With one extra one after a frozen word, a V register takes the shorter descent
  at gap residue 1 and the full descent at residues 2 and 3. In all three cases a
  word of size x leaving a train of size p has a charged prefix of 8·Lp(p) + 4x + 19
  cells. The irregular K1 arrival has gap residue 2 and wakes the word in the same
  way ([`lin3h80_wake.word_wakes`](proof/e242_to_f44_endv.v#L45)). One theorem crosses the word for every such contact ([`lin3h80_wake.cross_frozen`](proof/e242_to_f44_endv.v#L78)).
  At residue 0 the frozen word extends the V word directly. Any suffix of the
  required length gives the lower bound on its value ([`lin3e621_exit.zero_row`](proof/e242_to_f44_endv.v#L329)).
  The run of a child behind an overflowed parent is the predicate [`lin3e16_child.Child`](proof/lin3e16_child.v#L40). One law proves it wherever
  the general argument uses it, and there is no other proof of it ([`lin3e16_lives.child_lives`](proof/lin3e16_lives.v#L104)).
  Let the child have width n = P + 1 and arrive with the value Y. If P ≥ 12, Y is 0 or at least 3, and
  15Y < 44·4^n, it lives, whatever the digits of Y are. Every caller therefore only bounds Y.
  The child touches the frozen word behind the parent like any other object. This leaves
  a register in front of a train of gaps 6·Lp(P), …, 6·Lp(1), 6. From here on the child falls like a merge,
  by the same theorem ([`one_fall.long_fall`](proof/one_fall.v#L353)). Only the tail behind its last digit differs. Its price at the first gap is 6·4^n − 2Y, and behind that gap the price leaves 8/15 of the
  train exactly if 15Y < 44·4^n. Behind the train the child settles in the first blanks and turns there
  ([`one_fall.fall_short`](proof/one_fall.v#L333)). The units it leaves on its way are the cells it takes,
  so its token follows from the ends of its run alone ([`lin3e16_lives.child_cells`](proof/lin3e16_lives.v#L85)).
  The parent only needs the child's run and an upper bound on its final register
  ([`lin3e16_lives.child_at`](proof/lin3e16_lives.v#L127)).
  A separate calculation supplies the register tables used by the proof. Coq checks 39,037 and 37,360 repetitions of the step that also runs from the blank tape ([`lin3zh_step.steps_ok`](proof/lin3zh_step.v#L42)). The run leaves the continuation beyond the first blank gap untouched. Extra blanks and any following tape can therefore be supplied there ([`lin3e56_memo.seed_runs`](proof/e25_to_e67_next.v#L82)).
  Starting with a register of width M and a train of depth q gives a final register of width M+q+3. The price in front of the train determines the register value, and the count of cells determines the counter ([`lin3e22_fam.fresh_cross`](proof/e22_to_e57_ev.v#L71)). Forming the ending adds seven to the sum of the counter and the occupied cells in the word. At the prescribed width this sum and the word value supply the data for overflow, for the pass that produces the next stack, and for the child call ([`lin3e22_aend.registerE_ovf`](proof/e22_aend_to_aend.v#L63), [`lin3e55_aoff.push`](proof/e29_to_e55_aoff.v#L30), [`lin3e67_pre.prefix_law`](proof/e25_to_e67_next.v#L189)).
  The child price cancels when the outgoing gap and the register total are added. The remaining offset is −2Y − 12p − 31 for a child argument Y and table width parameter p. For a = Lp(m) the table has p = 46a + 12 and Y = 80a + 28, so the offset is −53 − 178(4a + 1). The calculation includes the initial table at m = 0 ([`lin3e67_pre.child_offset`](proof/e25_to_e67_next.v#L167), [`lin3e69_lci.table_offset`](proof/e63_to_e72_lev.v#L141)).
  Put F = 4096·16^p. For m ≥ 1 the table price t has the form ⌊(U + 5R)/15⌋ + 6. The scaled child price U has leading term 22F², and the register contributes 0 ≤ R ≤ 64F. Both parities give 4F² + 100F ≤ 3t ≤ 5F² − 100F ([`lin3e69_step.table_price`](proof/e56_to_e71_step.v#L46), [`lin3e84_level.level_time`](proof/e56_to_e84_odd.v#L73)). At a pinch entry this bounds the landing value between F²/3 and 2F²/3 ([`lin3e196_num.landing_bound`](proof/e101_to_i18_meter.v#L71)).
  An early level is given by its number m, a tail K and a time t ([`lin3e67_step.levelOf`](proof/e63_to_e72_lev.v#L63)). All its other numbers depend on m alone, and the facts about them hold for every K and t ([`lin3e67_lock.level_num`](proof/e63_to_e72_lev.v#L187), [`lin3e67_lock.level_lock`](proof/e63_to_e72_lev.v#L185)). The induction over the levels therefore proves only that the two columns run ([`lin3e72_join.seq_runs`](proof/e56_to_e84_odd.v#L131)). Most later laws use only the numbers.
  The statement carried from level to level is this: for every m there are a tail K and a time t such that the run on K with input gap x succeeds for every x above a bound, and its outgoing gap is x − t plus a number of m ([`lin3e71_step.prefixAt`](proof/e56_to_e71_step.v#L86), [`lin3e84_level.level_prefix`](proof/e56_to_e84_odd.v#L96)).
  The two columns of the table share the tail K. Two of these runs, one at each required gap, therefore certify the table of the level ([`lin3e71_step.level_runs`](proof/e56_to_e71_step.v#L97)).
  The bound is x ≥ A + 3F/4 for both parities. Here A − 2 is the length of the row that the stop leaves when it overflows, and t depends only on A and m ([`lin3e70_step.stopA`](proof/e70_to_e84_gen.v#L27), [`lin3e70_step.stepTime`](proof/e70_to_e84_gen.v#L35)). A is at most 2F, and at most F/4 at an even level ([`lin3e84_level.level_stop`](proof/e56_to_e84_odd.v#L59)).
  Parity decides only which register makes the stop. A register of p+1 letters falls through p+1 markers if 15 times its price is at least 8·4^(p+1). At an odd level the factor is about 30. At an even one it is about 7.5, so this register takes a single marker and leaves two tokens, one more entry of the list. The register behind it, with p+2 letters in front of p markers, makes the stop. In general the factor is 30 or 7.5 plus a term that falls with a. At level number 0 this term is still large enough: the factor is 8.85 there, so the first level stops like an odd one although its number is even ([`lin3e69_stop.stop_crosses`](proof/e63_to_e72_lev.v#L437), [`lin3e72_climb.even_crosses`](proof/e72_climb_to_climb.v#L204), [`lin3e70_step.stepTail`](proof/e70_to_e84_gen.v#L29)). The same rule starts at the level-2 table using the six-digit window and its seven-digit extension ([`lin3e71_step.st3`](proof/e56_to_e71_step.v#L176)), then continues through the sequence ([`lin3e72_ind.seqL`](proof/e56_to_e84_odd.v#L112)).
- **Levels 3 to 7, by laws, with their own numbers.** Most of the laws used here have the level as a variable, and many of them are those of section 4. At level 4 Coq also computes with descriptions of pieces of the tape, but it runs no machine step there.
  The table counts the rows above the root, without the contact row.

| level | kind | rows | root's cut | last turn | cuts of the rows |
|---|---|---|---|---|---|
| 3 | fold | 0 | - | 9 | |
| 4 | child | 0 | 50 | 50 | |
| 5 | line | 1 | 209 | 214 | 49 |
| 6 | pinch | 2 | - | - | -, 49 |
| 7 | fold | 3 | - | - | -, -, 49 |

A dash means the exact number is unnecessary here.

- **Level 3** ([`lin3zl3_root.level4_ten`](proof/zl3_start_to_rear.v#L172)). Its root is the only row, and it makes one ascent and ten visits.
  - The gap left at the first death pays for the first ascent, by the law of every regular level. The register then crosses the trail of that ascent and the frozen far side, together of size 10,195 ([`lin3zl3_start.contact3`](proof/zl3_start_to_rear.v#L44)).
  - Visit 2 pays, so visits 0 to 8 are ordinary turns of the root's row, which is entry 0 of the table of rows ([`lin3zl3_root.visits3`](proof/zl3_start_to_rear.v#L105)).
  - Visit 9 is the last turn. It crosses four markers and then the suffix, by the theorem for the last turn of any row ([`lin3zl3_root.root3_ten`](proof/zl3_start_to_rear.v#L145)).
- **Level 4** ([`lin3ya4_cover14.step_child`](proof/xz1_to_ze1_level.v#L47)). It takes the general step of a child. It is entered from the rear of level 3 like any level from the one before ([`lin3v11_rear.enter`](proof/v06_to_x47_face.v#L56)). It is the case M = 0 of the regular opening, with no row above the root ([`lin3f49_tail.history_v`](proof/e623_to_w03_size.v#L146)).
  - The first three visits are ascents. They leave the entire suffix
    unchanged, so the count used at the first contact is exactly the
    one from the opening ([`lin3e623_top.ten_visits`](proof/e573_to_e601_four.v#L319)).
  - The opening and final block use one plan at every ordinary level. Two visits prepare a pair, the next makes the exit, and any valid payment permits the last seven visits ([`lin3i13_top.ten_plan`](proof/e724_to_xv5_poly.v#L264), [`lin3zh2_arm.ten_base`](proof/e573_to_e601_four.v#L130)).
  - After a call the root takes up to three idle steps, stopping at its next call or its cut, whichever comes first ([`lin3xz1_pass.row_walk`](proof/xy2_to_xz1_pass.v#L407)). At level five the last call at 208 reaches 209 with no idle steps. At level four call 9 is at date 48. The root accepts that call and takes just one idle step, at 49. Its cut is 50, also its last turn for the regular start ([`lin3xw9_base.root_dates`](proof/exv_to_exv_dates.v#L17)). The payment on visit three funds the rise and the remaining visits. The same seven visits as at higher levels leave the register ready at visit ten ([`lin3i13_top.contact_plan`](proof/e724_to_xv5_poly.v#L198), [`lin3root_stop.over_contact`](proof/xv5_to_yb1_mroot.v#L34)).
  - The two contacts leave a train, a plain register or a frozen register. Each contact adds the width of its register and a correction of zero to two cells, whatever the residue of the gap ([`lin3e626_kind.crosses`](proof/e242_to_f44_endv.v#L35), [`lin3f49_tail.history`](proof/e623_to_w03_size.v#L129)). A far side sees only the register and its mass: whatever it pays there returns through all the rows above by one theorem ([`lin3e526_join.visit_exit`](proof/e311_to_e525_entry.v#L107)). Its only premise about the way there is [`lin3e529_install.leads`](proof/e53_to_e231_rear.v#L96), proved row by row ([`lin3e529_install.row_leads`](proof/e53_to_e231_rear.v#L102)) for the two stops there are: the last register of a short path and the contact with a loose row. What the last register pays there is one theorem too ([`lin3h80_last.blank_leaf`](proof/e242_to_f44_endv.v#L209)): its kind fixes the suffix it leaves, its size the width, and the margin of its value bounds the price from both sides ([`lin3h80_last.margin_leaf`](proof/e242_to_f44_endv.v#L241)). On the way there it makes contacts and reads trains and ends as in the rows, and keeps one margin ([`lin3h80_wake.cross_suffix`](proof/e242_to_f44_endv.v#L117), [`lin3e621_exit.far_leaf`](proof/e242_to_f44_endv.v#L357)).
  - The child starts at date 50. The estimate for its first two gaps also applies at later child levels ([`lin3f10_entry.child_entry`](proof/e122_to_i44_rear.v#L248)). It crosses its own trail and then the root by the same reader as at every other level ([`lin3root_stop.over_contact`](proof/xv5_to_yb1_mroot.v#L34)). Which marker the root spends and which slot it left are not computed: the width behind the root is at least 133,372 cells in every case ([`lin3yb1_own.route_room`](proof/x32_to_yb1_grow5.v#L36)). The contact row behind it is crossed by the same theorem, and the suffix as at every other child ([`lin3xy6_step.child_end`](proof/xy6_size_to_step.v#L47)).
  - Each of the three suffixes gives a permitted opening for level 5. The final height is one more than a number in the window that every later line uses, read for one row: from 996,882 to 1,966,245 ([`lin3f84_kind.far_end_d4`](proof/c5_to_f84_kind.v#L66), [`lin3v17_lsize.lineWin`](proof/ex1_to_ya1_cond.v#L29)). The cells consumed give an upper bound on the gap ([`lin3f85_top.paid_end`](proof/xy6_size_to_step.v#L17)). A lower bound supplies the credit for this line and later ones ([`lin3x06_line.first_register`](proof/ex6u_to_xz5_up.v#L17)).
- **Level 5** ([`lin3x06_line.line_ready`](proof/ex6u_to_xz5_up.v#L30) to the tenth visit, then [`lin3ze1_cover.level_step`](proof/xz1_to_ze1_level.v#L33)) is a line with one row. The dates below are dates of the root. The row is visited at every fourth of them, the contact row at every sixteenth.
  - *Dates 1 to 28.* The opening moves bring the machine to the common starting condition for a line ([`lin3i26_open.opened`](proof/c5_to_c5_start.v#L131)). Starting at date 9, four visits to the second row expose a short register at the right end of the tape ([`lin3e583_four.first_exit`](proof/e270_to_e615_leaf.v#L602)).
  - *Dates 28 to 45.* Here M = 1. The short exit takes one turn and leaves the root at date 29. The payment buys four visits to the second row. These take sixteen root turns, so the contact row is ready at date 45 ([`lin3e623_top.descend`](proof/e573_to_e601_four.v#L272)).
  - *Dates 45 to 209.* The same ten visits work on this line and all later lines. Two prepare the contact row, the third reaches the register at the rear, and seven more bring the root to date 205 ([`lin3zh2_arm.ten_base`](proof/e573_to_e601_four.v#L130), [`lin3e623_top.ten_visits`](proof/e573_to_e601_four.v#L319)). Three quiet turns bring it to date 208. The root then calls the second row, which pays at date 49 and advances to 50 ([`lin3xz1_pass.row_walk`](proof/xy2_to_xz1_pass.v#L407)).
  - *The end.* At date 209 the root is over its ceiling for the first time ([`lin3h68_root.root_date`](proof/e445_to_i49_final.v#L288)). The bounds on the charge place the last turn at 214. Whether the root stops there or one turn later is decided by the law of all levels ([`lin3ya5_stops.last_visit`](proof/v20_to_ya5_stops.v#L660)), and the size law covers both. Since turn 213 precedes that cutoff, marker zero is still affordable at turn 214 ([`lin3w23_marker.kept`](proof/e726_to_xu2_inst.v#L119)). The second row has its cut at 49. The stack can therefore start its return at that date, one turn before deadline 50 ([`lin3xz1_state.resume`](proof/xy2_to_xz1_pass.v#L267), [`lin3e716_iter.walk_interval`](proof/e556_to_i44_tape.v#L104)). The same rule handles the walks on all lines, including this one. The last pass crosses the root, the second row and the contact row ([`lin3root_stop.over_contact`](proof/xv5_to_yb1_mroot.v#L34)), and meets the register at the right end ([`lin3ze1_cover.level_step`](proof/xz1_to_ze1_level.v#L33)).

  **How much width the first pinch needs.** From the opening through the return to the root, the proof for M = k−4 rows includes the single row at level 5 ([`lin3x06_line.line_ready`](proof/ex6u_to_xz5_up.v#L30), [`lin3e623_top.tenth`](proof/e573_to_e601_four.v#L166)). Write v for the register height minus one. The short exit gives v + 1,966,261 + 2. The contact adds 4,018,856. The choice of suffix at the two exits adds a correction of zero to four cells ([`lin3v17_lsize.top_heights`](proof/ex1_to_ya1_cond.v#L15), [`lin3e626_kind.crosses`](proof/e242_to_f44_endv.v#L35)). Thus the suffix width satisfies the general bounds for one row, which here are 6,978,055 and 8,037,696 cells ([`lin3v17_lopen.line_bounds`](proof/ex1_to_ya1_cond.v#L40)). The same calculation provides room at the end of every line ([`lin3f49_tail.tailWidth`](proof/e623_to_w03_size.v#L124), [`lin3v05_end.end_facts`](proof/e623_to_w03_size.v#L171)).
- **Level 6** is a pinch. The first application of [`lin3v11_rear.enter`](proof/v06_to_x47_face.v#L56) supplies its entry. It takes the same step as the first line ([`lin3ze1_cover.level_step`](proof/xz1_to_ze1_level.v#L33)).
  The contact at depth i has i+2 caller rows. Taking i = 0 gives the two rows of level 6. Both openings present a stack with ten visits, its full row and an unswept suffix ([`lin3e623_top.tenth`](proof/e573_to_e601_four.v#L166)).
  A single account of the prices takes the register from the opening to that visit ([`lin3zh0_arrive.entrance`](proof/e623_to_w03_size.v#L42), [`lin3f49_tail.history_v`](proof/e623_to_w03_size.v#L146)).
  The exit uses the same sweep at depth zero as at every greater depth.
  For the contact price T and return width q, the ending height is q+7T plus 24 to 26 cells, according to the front and the head digit ([`lin3zh8_top.cross_contact`](proof/f80_to_zh8_top.v#L25)). It lies between 9T and 20T+26. That gives the entry condition for the next level for every remainder of the gap modulo 4.
- **Level 7** is a fold. The entry condition ([`lin3zh0_arrive.entrance`](proof/e623_to_w03_size.v#L42)) allows a frozen register as well as the ordinary case.
  At the tenth visit the same bound on the length of the remaining tape works on both sides ([`lin3f49_tail.history_v`](proof/e623_to_w03_size.v#L146)).
  Just as at level 6, [`lin3ze1_cover.level_step`](proof/xz1_to_ze1_level.v#L33) goes to the tenth visit of the next level, here level 8.

  At level 4 the root ties, so it must pay its toll at its cut C. Six bits past the
  ceiling suffice for that, and every root that ties has them ([`lin3xw9_base.root_dates`](proof/exv_to_exv_dates.v#L17)).
  Level 6 can use either outcome ([`lin3xy2_rows.choose`](proof/xy2_to_xz1_pass.v#L382)).
  The bounds on the cut and the last turn of the root come from the same estimate ([`lin3e547_rate.growth_bits`](proof/e311_to_e525_entry.v#L227)): an amount that grows by a
  known factor at each date is held against a ceiling. The plain multiplier has less than 36 bits and the marked one less than 38, and over
  32 dates less than one bit is missing ([`lin3e547_rate.plain`](proof/e311_to_e525_entry.v#L221), [`lin3e547_rate.marked`](proof/e311_to_e525_entry.v#L223)). So the root gains 37 bits a date and the blocks 36.
  Use the ordinary starting mass, which is 16,336 times the starting
  mass on the line ([`lin3h68_root.mass_scale`](proof/e445_to_i49_final.v#L276)). Multiply it by 2^P0K(k)
  and divide by the limiting mass.
  The ratio exceeds 2^(2k+131) and is at most 2^(2k+137). Use the lower endpoint
  on an accepted date and the upper one on a rejected date
  ([`lin3e547_bounds.root_bits`](proof/e311_to_e525_entry.v#L366), [`lin3e699_bound.turn_bits`](proof/e445_to_i49_final.v#L160)).
- **Computation inside Coq** (`vm_compute` or `vm_cast_no_check`) occurs in the start, and
  for finite checks inside the general laws. Coq's virtual machine is therefore part of what is trusted. The number of files is given below.
- **Axioms:** the proof uses none, as `Print Assumptions` shows. BusyCoq's file of tactics (`LibTactics.v`) declares one, `inj_pair2`; the proof loads that file but does not use the axiom.
- **Not part of the proof:** the simulators and Python models used to find laws.

Size: 270 files with 42,508 lines and 3,232 lemmas and theorems; 20 of the files use `vm_compute` or `vm_cast_no_check`.

The 17 files of the base library, about 13,000 lines, are not counted.

Almost all of the counted lines are in files that serve the step from each level to the next (the theorems in the table in section 3).

The proof was written by AI agents. Names are stage numbers, not descriptions. The first release (v1.0.0) had about 753,000 lines in 8,749 files;
unused parts, copies of the same argument and repeated headers have been removed since, the run is now evaluated only up to the start of level 3, and small files were merged. The statement `never_halts` is unchanged.

## 6. Where to start reading
1. Start with the [statement file](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v) beside this folder. It checks the twelve transitions, the blank tape and the definition of halting. It proves `nonhalt` by [`lin3ybc_final.never_halts`](proof/lin3ybc_final.v#L31) and prints the assumptions.
2. [`lin3ybc_final`](proof/lin3ybc_final.v) (file `proof/lin3ybc_final.v`) gives the condition `at_level`, the step `next` from each level to the following one, and the conclusion `never_halts`. Its corollary `runs_forever` says the same without the word "halts".
3. [`lin3zl3_root`](proof/zl3_start_to_rear.v#L94) reaches the tenth visit in level 4. [`lin3v11_rear`](proof/v06_to_x47_face.v#L12) defines the event at the end of a line, pinch or fold and makes the start of the next level from it.
4. [`lin3xy2_rows.choose`](proof/xy2_to_xz1_pass.v#L382) gives the split of a row and [`lin3xz1_pass.tower`](proof/xy2_to_xz1_pass.v#L567) joins the rows, from the contact row down to the root. Then the step theorems in the table of section 3.

The machine type, the step relation and halting are BusyCoq's own definitions (`TM.v`, `BB62.v`, `Individual62.v` in `verify`).

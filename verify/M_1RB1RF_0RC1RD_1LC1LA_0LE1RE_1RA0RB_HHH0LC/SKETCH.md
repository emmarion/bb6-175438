# Sketch: why BB(6) holdout #175438, `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC`, never halts

This is a reading guide to the Coq proof, not a second proof. Where the two differ, the Coq files are right. The files call the machine L3.

The names in this guide link to the corresponding Coq declarations.
A file named `A_to_B.v` groups a sequence of modules. To locate another module, look for `Module NAME.` in `proof/`.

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
The key is to recognize a point in the run where the first short stack and every later stack give the **same condition**.
Coq checks the run from the blank tape to the opening of level 4 ([`lin3z10_open4.blank_open4`](proof/lin3z10_open4.v#L15)).
The first child and the first line take the machine from there to the contact near the end of level 5
([`lin3c5_end.first_rear`](proof/c5_armed_to_end.v#L313)). That is the first induction checkpoint.

At checkpoint j we have just reached the rear of the stack on the line at level 5 + 4j.
The condition [`lin3ybc_final.checkpoint`](proof/lin3ybc_final.v#L13) is [`lin3v11_rear.rear`](proof/v06_to_x47_face.v#L233) with the parameters of the coming pinch.
It describes the tape, the register remaining at the rear and inequalities on sizes. Any configuration satisfying
those conditions works. In particular the proof can forget how the earlier levels reached it.

Theorem [`lin3ybc_final.cycle`](proof/lin3ybc_final.v#L15) takes the machine from any such state to the next checkpoint in a positive number of steps.
Here k = 6 + 4j. An ordinary entry, [`lin3v05_end.entAt`](proof/e623_to_w03_size.v#L542), gives the form of the tape and room for the register to run.

| level | part of the run | result | theorem |
|---|---|---|---|
| k−1 | finish the line | ordinary entry to k | [`lin3v11_rear.enter`](proof/v06_to_x47_face.v#L240) |
| k | pinch | ordinary entry to k+1 | [`lin3ze1_level.level_wide`](proof/xz1_to_ze1_level.v#L458) |
| k+1 | fold | ordinary entry to k+2 | [`lin3ze1_level.level_wide`](proof/xz1_to_ze1_level.v#L458) |
| k+2 | child | [`lin3x32_frame.lineEntry`](proof/ex1_to_ya1_cond.v#L174) for k+3 | [`lin3ya4_cover14.step_child`](proof/xz1_to_ze1_level.v#L415) |
| k+3 | line up to contact | next checkpoint | [`lin3yb7_step.to_rear`](proof/xy1_to_yb7_step.v#L1139) |

The two pieces of a line at opposite ends of the table add up to one level. The distance from one checkpoint to
the next is four levels. The first cycle uses exactly the same proof as all the others. The child passes the line
the register that actually remains and a range for its height. The line uses those data directly.
The first checkpoint follows from the blank tape by [`lin3c5_end.from_blank`](proof/c5_armed_to_end.v#L333). BusyCoq's `progress_nonhalt`
then turns the cycle into nonhalting.

**Why the period is 4.** At the start of a level the head stands between a stack of blocks on its left and, on its right, a long blank gap followed by the
remains of a register. Two parities decide how the level ends. One is the parity of k, which selects one of two forms of the left side ([`lin3e96_ind.DthAt`](proof/e74_to_e96_ind.v#L667)). The other is
the parity of the number of blocks. The blocks are used up in pairs, so one or two are left at the end. For a regular start, one is left exactly when k mod 4 is 3 or 0
([`lin3f02_child.left_one`](proof/e122_to_i44_rear.v#L668), where m = k-3). On the tape:
- **pinch**: two blocks are left; **fold**: one is left, in the other form.
- **child**: one is left, in the pinch's form. A new register, the child, then runs in front of an older one that is still suspended ([`lin3f02_last.tail_child`](proof/f02_to_f02_last.v#L62)).
  The next start is therefore irregular: it has one block fewer ([`lin3h01_single.irr_less`](proof/lin3h01_single.v#L6)), and right of the gap stand a frozen register and what the child left.
- **line**: the level with that irregular start. The missing block changes the count from two left to one ([`lin3h94_fold.left_line`](proof/e20_to_xh4_ser.v#L218)), and the level ends in the regular shape.

**Why start with two short levels?** Level k has k−4 rows above the root. Level 4 has none, level 5 one and level 6 two.
For instance, a row at date 49 with deadline 50 can take only one more ordinary visit. A proof using several spare visits would fail here.
Section 5 gives the opening argument. Once it reaches the first checkpoint, even the pinch at level 6 and fold at level 7 use the general step.

## 4. Why a level always succeeds
A level is taken apart into three questions, answered separately and then composed.
- **The stop**: how does the level's last turn end? `chooseStop` compares one number with five thresholds, giving six cases. Pinch and fold always have a stop with a law ([`lin3ze1_level.reg_stop`](proof/xz1_to_ze1_level.v#L449)).
- **The root.** The lowest row can stay as it stands or give the first row above it one more visit. The same classification works for pinch, fold and child, with the head digit and the margin as parameters ([`lin3ya6_proot.root_cases`](proof/xv5_to_yb1_mroot.v#L1168)).
- **The rows** above the root: the hard part, described below.

**The numbers of a row.** Level k has rows j = 0, ..., k-5 above the root. A row receives visits from below.
- The row stores a list of numbers, changed by each visit; a **marker** is a position in that list. The **price** after u visits is the number at marker u/2 (rounded down).
- The **toll** is a fixed amount for the row's register size P, (32·4^P - 9P - 20)/3. It is the blank space used up when a visit is paid in full.
- The **date** is the first u at which the price passes a fixed ceiling, a little under 4^P/4, or the **deadline** if that comes first.
- The root gives row 0 its deadline. If row j stops at d, row j+1 receives one visit per complete block of four after date 9. Its deadline is ⌊(d−9)/4⌋. The proof uses this recurrence from the first row on ([`lin3xu0_row.rM`](proof/xe2_to_xy4_adic.v#L40), [`lin3xu0_row.rU`](proof/xe2_to_xy4_adic.v#L45)). The level k and row index j determine all these numbers.

**Turns and the root.** A level advances in turns; in each turn the head brings one number to the rows on its right. A charge grows by a constant factor with every turn, and the **last turn** is the
first one at which it has reached its bound, so that another regular turn is no longer guaranteed ([`lin3e699_guard.lastTurn`](proof/e270_to_e615_leaf.v#L1472)); what follows is the stop. The **root** is the lowest and smallest of these
rows, the one that every turn meets first. On turn C it takes the price at marker (C+1)/2, rounded down ([`lin3e259_index.markerAt`](proof/e237_to_xx0_contact.v#L375) and [`lin3yb1_mnum.lx`](proof/lin3yb1_mnum.v#L19)).
Its date is the first turn at which its price is above its ceiling. A root is called **empty** when this date is even and its price is then still at most about 8·4^P,
below the toll of about 10.7·4^P ([`lin3e670_initial.rootEmpty`](proof/e450_to_xw2_fold.v#L107)): over the ceiling, but not yet able to pay. The word does not mean that nothing is stored in it. Paid and empty are not the only cases.
This is for regular starts; the line has its own versions.

**Two crossings.** For two of the six stops, `CrossTwo` and `CrossFour`, the slot occurs one or three pairs after the start of the turn. Counting from the fourth pair gives the shorter crossing two extra turns. This gives a common calculation for both crossings on all three routes ([`lin3yb3_site.cpTurns`](proof/v20_to_ya5_stops.v#L875), [`lin3yb3_cover`](proof/v20_to_ya5_stops.v#L1344)). Both origins also use the same short merge ([`lin3xh4_ser.merge_series`](proof/e20_to_xh4_ser.v#L681)). For X = 4^P, one estimate puts 15 times the deficit strictly above 352X and at most 480X ([`lin3xu9_site.merge_window`](proof/xu9_to_ya5_site.v#L425)).

**What to keep from a row.** Let u be the date of a row and m its deadline. When u = m the row is **tied**.
If u < m and the price has reached the toll, the row is **paid**. Both cases retain the original slot at u.
In the unpaid case, one more visit leaves a replacement slot at u+1. It may also send a visit to the next row.
This is a **carry**. In all cases the proof saves a slot on the tape, the date at which it is ready, the positions
for the returning heads and whether it sent a carry ([`lin3xz1_state.xstate`](proof/xy2_to_xz1_pass.v#L967)).

From level 6 on, [`lin3xy4_cut.row_stateC`](proof/xy2_to_xz1_pass.v#L1218) supplies this description for the pinch, fold and child.
For lines from level 9 on, the corresponding law is [`lin3yb7_step.law_all`](proof/xy1_to_yb7_step.v#L1094). A slot saved at the deadline can be read at once.
An earlier slot can be advanced to the deadline by ordinary turns. This works even if the replacement
at u+1 is already at the deadline. Both head digits use the same rule for reading the slot
([`lin3xy0_link.read_slot`](proof/e764_to_ya6_gone.v#L399)).

**Where a carry can go.** A carry requires u divisible by 4 ([`lin3zg_free.carries`](proof/xy2_to_xz1_pass.v#L591)).
The last row has date 49. In particular it can never send a carry.
This one date eliminates the need to classify all the rows near the top.
The price bounds at 48 and 49 give the exact last date on the ordinary stack
([`lin3xw3_low.last_date`](proof/e764_to_ya6_gone.v#L101)). When a row carries, the proof uses the price of the sending row
to show that its successor can accept the extra visit, even if the successor is tied
([`lin3ze1_cover.up_any`](proof/xz1_to_ze1_level.v#L97)).

**Why the walk closes.** The rows above a given row are described by the tape that follows its slot.
A visit either leaves this tape alone or performs the one extra visit just justified.
The next row is ready in either case. Starting from [`lin3ze1_cover.states`](proof/xz1_to_ze1_level.v#L158), a single induction
reads the rows in order and bounds the growth of the register ([`lin3ze1_cover.read_stack`](proof/xz1_to_ze1_level.v#L124)).
The head digit is a parameter. The line uses these same row operations in [`lin3yb1_rowsN.stack`](proof/xy1_to_yb7_step.v#L561).
With *a* intervening rows, ten visits at the top take 10·4^a visits at the bottom.
The bottom starts at 3·4^a−3 and reaches 13·4^a−3. The clocks of adjacent rows agree at every date. Only the payment proof needs the bound on visits ([`lin3ex6u_c_i27_grow.rows_linked`](proof/e415_to_e415_join.v#L1537)). The same bounds cover shorter stacks ([`lin3xy1_tower.tower_ok`](proof/ex6u_to_xz5_up.v#L574)).

**Growth.** On all four kinds of level a row with deadline m and width P receives credit m(P+7).
The next width is 4P+8. At date u the next deadline a satisfies 4a+8 ≤ u, even at the root of a line.
The decrease in credit pays for the row and a possible extra visit ([`lin3v06_grow.charge`](proof/e556_to_i44_tape.v#L1688)).
Each reading spends at most the difference between its credit and that of the next row
([`lin3xz1_grow.read_budget`](proof/xz1_to_ze1_level.v#L43)). The differences add up to the first credit minus the last.
For example, [`lin3xz1_grow.grow_all`](proof/xz1_to_ze1_level.v#L74) bounds the total growth on the ordinary stack by nine times the top width.

**How a child starts the next line.** The stop applies to any root that the child can sweep over,
whatever the rest of the tape ([`lin3ya5_stops.rear_stop`](proof/v20_to_ya5_stops.v#L1468)). A late root can give the first row above
it an extra visit ([`lin3ze1_cover.root_walk`](proof/xz1_to_ze1_level.v#L246)). The reading of that first row then gives a stronger lower
bound on the returning register's height. This lets the child read the whole stack from row zero
([`lin3ya4_list1.rows_C`](proof/xz1_to_ze1_level.v#L303)). The result is combined with the root and stop in [`lin3ya4_cover14`](proof/xz1_to_ze1_level.v#L406).

There is a useful way to estimate the height after many rows. A width P becomes 4P+8, a gain of
3P+8. The corresponding height gains 3P+9. Their difference thus increases by exactly one per row
([`lin3i25_sizes.farE_balance`](proof/e415_to_e415_join.v#L1343)). The proof needs only the resulting interval for the height
([`lin3v17_lsize.handWin`](proof/ex1_to_ya1_cond.v#L48)) to pass from the child to the line.

## 5. General laws and computation
- **In the cycle, by general laws.** The transitions in section 3 work for every cycle index, beginning with zero.
  The following are some of the ingredients.

  - The same landing and merge cover the first visits in rows 2 and 3 and the later visits ([`lin3e494_place.place_land`](proof/e494_to_h10_route.v#L201), [`lin3e494_step.stripe_merge`](proof/e494_to_h10_route.v#L259)). For row j and index i, the range is 2j+4 ≤ i ≤ 12k with either j ≤ 9 or 3j ≤ i.
    The finite check for j from 2 to 9 is independent of the level ([`lin3e493_tail.supported`](proof/e89_to_e493_accept.v#L606)). The first visits use equality at i = 8 and i = 10. The merge reads the window given by [`lin3e509_window.lower_window`](proof/lin3e509_window.v#L126) directly.
  - The two openings and later shifts use the same base 4 digit test. The proof chooses the width from the factor in the contact amount ([`lin3e514_gate.factor_window`](proof/e488_to_e607_rise.v#L105)). The small levels from 4 to 7 are checked directly ([`lin3e492_prove.first_tests`](proof/e488_to_e607_rise.v#L156)).
    Both openings have a second window between k+5 and k+9 ([`lin3e498_window.choose_high`](proof/e497_to_i26_chain.v#L211), [`lin3xu7_high.high_all`](proof/e497_to_i26_chain.v#L137)). The proof works for every k from 4 for the regular opening and from 5 for the irregular one ([`lin3i26_chain.open_chain`](proof/e497_to_i26_chain.v#L242)).
  - The two words that a contact leaves pass their test by one theorem ([`lin3e510_spans.two_words`](proof/e481_to_e597_fixed.v#L116)). What a register looks like after it has touched an object is stated once for every factor, for a register with a head digit
    and for one without ([`lin3zg_core.touch_core_hd`](proof/e54_to_e90_res.v#L1318), [`lin3zg_core.touch_core_nil`](proof/e54_to_e90_res.v#L1339)); many kinds of object are cases of it, frozen V words and some others have proofs of their own.
  - How far a register gets is counted in one way on every kind of level. If a register passes an object of length n, then n is at most 16 times the loss of its value plus the growth of a potential that depends only on the
    register's size, head and kind ([`lin3f79_pot.Law`](proof/e131_to_f79_base.v#L228)). Such steps add up ([`lin3f79_pot.Law_trans`](proof/e131_to_f79_base.v#L231)), and each of them keeps the bound on the cells passed so far ([`lin3e758_meter.meter`](proof/e84_to_e734_frozen.v#L1363), [`lin3e758_meter.meter_move`](proof/e84_to_e734_frozen.v#L1369)).
  - What a register does with a slot of a row has one form, with the head digit as a parameter: 0 on the child, 1 on the other levels ([`lin3xu3_core.readG`](proof/f80_to_xv9_deep.v#L240)). Most kinds of slot are read by one theorem for both digits.
    This includes the slot at the bottom of the root. The same proof works behind a paid train ([`lin3ya4_miss1.slot_near`](proof/h95_to_xx3_read.v#L727), [`lin3ya4_miss1.paid_near`](proof/h95_to_xx3_read.v#L760)).
  - The budget of a row, and by what factor the next row is heavier, are one formula for any factor, offset and size ([`lin3e237_budget.row_budget`](proof/e237_to_xx0_contact.v#L305), [`lin3e237_budget.next_mass`](proof/e237_to_xx0_contact.v#L322)).
  - One test gives a lower bound for the dates at all depths ([`lin3xw7_top.safe_all`](proof/exv_to_exv_dates.v#L201)). If d counts rows down from the top starting at 1,
    the bound is 13·4^d + ⌊9·4^d/64⌋ − 3 ([`lin3xw3_top.dateFloor`](proof/xe2_to_xy4_adic.v#L145)).
    Its first values are 49, 207 and 838. The proof compares the 24th powers of the factors in the price test
    with powers of two. This gives enough precision to use integer exponents throughout ([`lin3xw9_num.B`](proof/exv_to_exv_dates.v#L19)).
    The simpler bound 52·4^(d−1) − 3 suffices for the marks left by the earlier visits ([`lin3xw7_clock.dateOK`](proof/f57_to_xw7_clock.v#L224)).

  - While a register reads, the proof keeps a margin for it ([`lin3e714_reserve.margin`](proof/e134_to_i06_rear.v#L193)). Its size depends on the register's kind, the scale X, its size q and a parameter r.
    The margin includes a multiple of X and a fraction of the width of the register's range. This width is 2·4^q without a head digit and 4·4^q with one ([`lin3e111_marg.zl`](proof/e111_conv_to_int.v#L37)).
    The fraction is the average of 1/r and 1/2^29 ([`lin3xs6_rel.dn`](proof/e134_to_i06_rear.v#L60), [`lin3xs6_rel.nu`](proof/e134_to_i06_rear.v#L61)). It stays at least 1/2^30, however many rows there are.
    Increasing r by one releases exactly 1/(2r(r+1)) of that width to pay for changing scale ([`lin3xs6_rel.margin_change`](proof/e134_to_i06_rear.v#L147)). The single steps of a reading,
    a marker, an end and a turn at a gap, are proved for every r >= 1 and every X >= 64 ([`lin3e714_step.marker_any`](proof/e134_to_i06_rear.v#L421), [`lin3e714_step.end_any`](proof/e134_to_i06_rear.v#L429), [`lin3e714_step.turn_any`](proof/e134_to_i06_rear.v#L439)); reading a train or a frozen word is put together from them.
  - To read one whole word there is one rule for both head digits ([`lin3x04_series.word_readX`](proof/e708_to_v21_tight.v#L244)). In two successive words the two corrections to the register's growth cancel.
    The register's walk over the whole words of a trail is one induction for both head digits ([`lin3x04_series.words_walk`](proof/e708_to_v21_tight.v#L306)); what stands behind the last whole word is read after it.
  - The line and the ordinary rows use the same estimate for marker prices. Dividing the mass by 16,336 preserves the lower bound on the stopping date ([`lin3xy9_top.ok_light`](proof/ex6u_to_xz5_up.v#L458), [`lin3xy9_top.low_natural`](proof/ex6u_to_xz5_up.v#L477)).
    Even after division, the price on the last row exceeds its ceiling at date 49 ([`lin3xy9_top.last_line`](proof/ex6u_to_xz5_up.v#L442)).
  - A row's account already bounds how much it can pay from above and below.
    Together with the starting digits this determines the bounds needed at the visit ([`lin3e686_chain.facts_from_account`](proof/e573_to_e601_four.v#L1049)).
    The payments then supply the starting digits and the account of the next row ([`lin3e687_link.ready_all`](proof/e573_to_e601_four.v#L1267)).
    This induction works even at level 6. The groups of payments starting at visits 1, 5, 9 and so on
    give a direct path through the rows ([`lin3e583_link.funded_guard`](proof/e318_to_i23_rows.v#L691)).
  - One step in a child row takes four steps in its parent. The first three are ordinary steps. The fourth carries the child's result up one row.
    Repeating this argument takes requests, hits, walks and transfers all the way to the root ([`lin3e619_request.climb`](proof/e235_to_x75_room.v#L754), [`lin3e619_top.at_root`](proof/e235_to_x75_room.v#L817)).
  - The return to a row uses that row’s own rule for visiting its markers, up to the date the caller pays for. The rule applies even when the row stops early ([`lin3xz1_pass.return_row`](proof/xy2_to_xz1_pass.v#L1266), [`lin3xz1_pass.pass_all`](proof/xy2_to_xz1_pass.v#L1289)).
  - On the way into a pinch, fold or child level each row from j = 0 onward is passed by one theorem, whatever state it is in ([`lin3xz1_pass.pass_x`](proof/xy2_to_xz1_pass.v#L1249)).
  - Reading the root row ([`lin3e786_fields.landed_fields`](proof/e450_to_xw2_fold.v#L201)) and making its last visit ([`lin3e787_shift.visit_now`](proof/e450_to_xw2_fold.v#L588)) are independent of what stands below it. At level 4 the root date is already the last turn. From level 6 on, [`lin3e787_shift.visits_to_shift`](proof/e450_to_xw2_fold.v#L612) takes an ordinary saved root to that last turn.
  - What stands below the root row is a variable. For any rear, the way from a root row that is first, full or empty at its root date to the place where the register stops is one theorem ([`lin3e787_site.root_siteB`](proof/e450_to_xw2_fold.v#L732)).
    Missing and occupied roots have laws of their own. Pinch, fold and child use one rule for the walk back over the root and the possible extra visit ([`lin3ze1_cover.root_walk`](proof/xz1_to_ze1_level.v#L246)). Both head digits use the same rule to rewind a saved row ([`lin3f80_f26_generic.row_rewind`](proof/lin3f80_f26_generic.v#L124)). The two readings are [`lin3v13_scan.rewind_read`](proof/c5_to_xv5_slot.v#L569) for head 1 and [`lin3zg_exit.sweep_walk`](proof/exv_to_zg_exit.v#L239) for head 0.
  - A trail starts in one of two ways, regular or irregular, and the laws on its free row take that as a parameter: one step of the row by a walk through its labels, and the shift of the row by one place
    ([`lin3e525_relay.walk_shift`](proof/e311_to_e525_entry.v#L95), [`lin3e610_shift.shift_roomO`](proof/e311_to_e525_entry.v#L43)). When the head is refused a turn in front of a pair, one theorem gives the finished trail for both starts and any number of turns behind it ([`lin3xm9_tail.tail_slot`](proof/e450_to_xw2_fold.v#L897)).
  - An unpaid row reaches its date before its deadline with its price below the toll. Common facts about earlier visits
    ([`lin3zg_free.freeRow`](proof/xy2_to_xz1_pass.v#L594)) follow on the ordinary stack from [`lin3xz3_inst.free_row`](proof/xy2_to_xz1_pass.v#L831) and on the line from [`lin3yb9_near.line_free`](proof/xy1_to_yb7_step.v#L1012).
    The same theorem then gives a readable slot or a carry ([`lin3zg_free.free_slot`](proof/xy2_to_xz1_pass.v#L760)).
    A carry gives a visit to the row above and leaves a bare gap ([`lin3xz1_rows.visit`](proof/xy2_to_xz1_pass.v#L1127), [`lin3yb9_near.carrySlot`](proof/xy1_to_yb7_step.v#L1037)). Both the ordinary visit and the possible extra visit
    can be proved with the rows behind the slot left as a variable ([`lin3zg_deck.slot_row`](proof/xy2_to_xz1_pass.v#L222), [`lin3zg_deck.slot_raise`](proof/xy2_to_xz1_pass.v#L209)).

  - For a returning register with head digit 1, the walk back over the root and then the rows above it has one proof for one row (level 5), two rows (level 6) and longer stacks ([`lin3xv4_link.sweep`](proof/f80_to_xv9_deep.v#L594)).
    Each row preserves the lower bound on the height of the returning register. The whole walk can lose at most one cell at the root, independently of the number of rows ([`lin3xv4_link.stackRead`](proof/f80_to_xv9_deep.v#L584)).
    On later lines the short ending differs from the lifted ending by exactly the upper width plus two ([`lin3yb1_own.short_offset`](proof/x32_to_yb1_grow5.v#L269)).
    Thus the ending widths fit one interval, and the same estimate used for the ordinary stack ([`lin3w11_size.cost`](proof/ex4_to_xp0_read.v#L393)) covers them all.
  - When the price at the root date is above AP (about 8·4^P) and below the toll, the same argument works on all four kinds of level ([`lin3yc1_miss.miss_form`](proof/xv5_to_yb1_mroot.v#L453)).
    It describes the visit to the next date, the bottom left behind and how the returning register reads it ([`lin3yc1_form.rootForm`](proof/e768_to_ya5_kstop.v#L1772)).
    The starting mass, head digit and margin are parameters. An empty root keeps an extra marker and needs a separate argument.
- **Up to the opening of level 4, by computation** ([`lin3z10_open4.blank_open4`](proof/lin3z10_open4.v#L15)). The run from the blank tape is evaluated inside Coq by one evaluator, [`lin3zh_small`](proof/lin3zh_small.v). The scripts give each move a name and a repeat count.
  Each move comes with a proof that it follows the machine rules. When a move cannot apply, the tape and state are unchanged. For example, placement uses a single rule whether the train is stored compactly or written out on the tape ([`lin3z09_eng.placeMoveY_sound`](proof/c4_to_z09_eng.v#L485)).
  Every script therefore ends in a reachable state ([`lin3zh_small.runS_ok`](proof/lin3zh_small.v#L136)). Coq checks that these scripts reach the exact opening of level 4. After this point no part of the run is evaluated.
  A separate calculation supplies the register tables used by the proof. Coq checks two short runs on local tapes padded with two empty runs apiece. Both must succeed. The result still holds when the blank gap grows or an allowed suffix is attached ([`lin3e56_memo.seed_runs`](proof/e25_to_e67_next.v#L283)).
  Starting with this level-2 table, the ordinary register rule gives the level-3 table. The first step uses the low digit windows with indices 6 and 7 ([`lin3e71_step.real3`](proof/e56_to_e71_step.v#L218)). The level-4 table is the next term of the same sequence ([`lin3e72_ind.seqL`](proof/e56_to_e84_odd.v#L26)).
- **Levels 4 to 7, by laws, with their own numbers.** Most of the laws used here have the level as a variable, and many of them are those of section 4. Coq computes with the numbers of a level, for instance to decide which turn is the last, and at level 4 with descriptions of pieces of the tape, but it runs no machine step there.
  The row that the run meets right at the entry is called the **contact row**; it lies above the rows counted in section 4.

| level | kind | rows | root's date | last turn | dates of the rows |
|---|---|---|---|---|---|
| 4 | child | 0 | 49 | 49 | |
| 5 | line | 1 | 208 | 213 | 49 |
| 6 | pinch | 2 | 844 | 867 | -, 49 |
| 7 | fold | 3 | - | - | -, -, 49 |

A dash means the exact number is unnecessary here.

- **Level 4** ([`lin3zl4_end.level4_crossed`](proof/zl4_end_to_end.v#L209), starting at [`lin3zl4_end.opening4`](proof/zl4_end_to_end.v#L207)). Its opening is the same theorem as for the levels from 6 on ([`lin3e607_seed.window_seed`](proof/e602_to_zl4_start.v#L520)).
  - The root's date is also the last turn ([`lin3zl4_row.date4`](proof/lin3zl4_row.v#L20), [`lin3zl4_child.turn48`](proof/lin3zl4_child.v#L70), [`lin3zl4_child.turn_bad`](proof/lin3zl4_child.v#L22)), so the walk past the root is done for this case separately.
  - At date 49 the child is entered ([`lin3zl4_child`](proof/lin3zl4_child.v)). The same estimate for the first two gaps works here and on later child levels ([`lin3f10_entry.child_entry`](proof/e122_to_i44_rear.v#L941)). The ordinary short contact proof retains the final digit when there are no waiting callers ([`lin3e636_short.inner_request`](proof/e235_to_x75_room.v#L991)). The child crosses its own trail, the root row, the contact row, which has had ten visits, and a single row behind that, and its end opens level 5 ([`lin3f85_top.paid_end`](proof/e209_to_zq_tail.v#L310)).
  - At the tenth visit the level-4 child arrives at FV. For later child levels the proof allows all three positions. One calculation gives the exact final width for a train in each case ([`lin3f80_f74_low.ten_end`](proof/f80_to_zh8_top.v#L104)).
  - The first line receives a KV register with no head digit and an exact size ([`lin3zl4_end.firstLine`](proof/zl4_end_to_end.v#L206)). The number of cells the child consumed gives an upper bound on the gap ([`lin3f85_top.paid_end`](proof/e209_to_zq_tail.v#L310)). A lower bound on the gap supplies the credit at level 5 and on later lines ([`lin3x06_line.start_line`](proof/ex6u_to_xz5_up.v#L648)).
- **Level 5** ([`lin3c5_end.first_rear`](proof/c5_armed_to_end.v#L313)) is a line with one row. The dates below are dates of the root. The row is visited at every fourth of them, the contact row at every sixteenth.
  - *Dates 0 to 28* ([`lin3c5_start`](proof/c5_to_c5_start.v#L368), [`lin3c5_date28`](proof/c5_armed_to_end.v#L16)). The opening moves bring the machine to the common starting condition for a line ([`lin3i26_open.prepared`](proof/c5_to_c5_start.v#L230)). By date 0 a train of blocks has been built. By date 11 it has become a frozen block, and at date 12 there is a new train ([`lin3i28_link`](proof/c5_to_i31_laws.v#L451)). In the turn from date 27 to 28 this one meets the right end of the tape. The proof bounds the amount left in the row ([`lin3c5_date28.level5_date28`](proof/c5_armed_to_end.v#L50)).
  - *Dates 28 to 47.* The amount left in the row creates the contact row ([`lin3c5_born.born`](proof/c5_to_i31_laws.v#L900)). Here there are zero intervening rows, so the stack between them is empty ([`lin3c5_call.first_tower`](proof/c5_armed_to_end.v#L220)).
  - *Dates 47 to 208.* The same ten visits work on this line and all later lines. Two prepare the contact row, the third reaches the register at the rear, and seven more bring the root to date 207 ([`lin3i41_tenf.born_ten`](proof/c5_to_f84_kind.v#L1522), [`lin3c5_call.first_ten`](proof/c5_armed_to_end.v#L229)). The root then calls the second row, which pays at date 49 and advances to 50 ([`lin3c5_visit.root_call`](proof/c5_to_xv5_slot.v#L295), [`lin3c5_call.level5_call`](proof/c5_armed_to_end.v#L245)).
  - *The end.* At date 208 the root is over its ceiling for the first time and pays at once ([`lin3c5_root.root5`](proof/c5_root_to_root.v#L151), [`lin3c5_root.pays5`](proof/c5_root_to_root.v#L158)); the last turn is 213 ([`lin3c5_size.turn5`](proof/c5_root_to_root.v#L42)). The root law and the last pass are those of the line. The row has its date at 49, one visit before its
    deadline 50, and it has reached its toll. The same price estimate as on later lines applies after scaling the mass by 16,336 ([`lin3c5_walk.mass_line`](proof/c5_armed_to_end.v#L157), [`lin3c5_walk.toll_line`](proof/c5_armed_to_end.v#L162)). So the last pass crosses it ([`lin3c5_walk.walk5`](proof/c5_armed_to_end.v#L186)), then the contact row, and reaches the register at the right end.

  **Why either parity works.** The contact with the plain register (`PlainB`) leaves a train of size 7,007,445 if the number read is even and a frozen register of size 7,007,447 if it is odd ([`lin3e626_kind.nextKind`](proof/e242_to_f44_endv.v#L745), [`lin3c5_size.size_after`](proof/c5_root_to_root.v#L60), [`lin3c5_size.trainZ`](proof/c5_root_to_root.v#L55)).
  The first checkpoint accepts either kind and every size in that interval ([`lin3c5_end.show_tail`](proof/c5_armed_to_end.v#L304), [`lin3c5_end.first_rear`](proof/c5_armed_to_end.v#L313)).
  Either register fits the common bounds. So the proof can forget which of the two outcomes occurred.
- **Level 6** is a pinch. The first application of [`lin3v11_rear.enter`](proof/v06_to_x47_face.v#L240) supplies its entry. The root is empty at date 844 and the last turn is 867 ([`lin3zh4_num.root6`](proof/lin3zh4_num.v#L178), [`lin3zh4_num.turn6`](proof/lin3zh4_num.v#L182)).
  The contact at depth i has i+2 caller rows. Taking i = 0 gives the two rows of level 6. A single account of the prices
  takes the register from the opening to the tenth visit ([`lin3zh0_arrive.entrance`](proof/e623_to_w03_size.v#L149), [`lin3f47_edge.contact`](proof/e623_to_w03_size.v#L344)).
  The exit uses the same sweep at depth zero as at every greater depth ([`lin3xs4_parts.finish_contact`](proof/e768_to_ya5_kstop.v#L50)).
  It supplies the entry condition for the next level for every remainder of the gap modulo 4.
- **Level 7** is a fold. The entry condition ([`lin3v05_end.entAt`](proof/e623_to_w03_size.v#L542)) allows a frozen register as well as the ordinary case.
  At the tenth visit the same bound on the length of the remaining tape works on both sides ([`lin3f49_tail.history_v`](proof/e623_to_w03_size.v#L465)).
  Just as at level 6, [`lin3ze1_level.level_wide`](proof/xz1_to_ze1_level.v#L458) gives the next entry, here at level 8.
  The child at level 8 and the line at level 9 take the machine to the second checkpoint.

  The proof represents tape segments as lists of (symbol, count) pairs. Formulas give the counts, and
  values of the order of 4^P are never written out in digits. Comparisons use upper and lower bounds of the form a·2^b, with a proof that each rounding is safe ([`lin3w08_pow`](proof/e39_to_w48_pow.v#L1134)).
- **Computation inside Coq** (`vm_compute` or `vm_cast_no_check`) occurs in the start, and
  for finite checks inside the general laws. Coq's virtual machine is therefore part of what is trusted. The number of files is given below.
- **Axioms:** the proof uses none, as `Print Assumptions` shows. BusyCoq's file of tactics (`LibTactics.v`) declares one, `inj_pair2`; the proof loads that file but does not use the axiom.
- **Not part of the proof:** the simulators and Python models used to find laws.

Size: 399 files with 154,155 lines and 11,091 lemmas and theorems; 99 of the files use `vm_compute` or `vm_cast_no_check`.

The 17 files of the base library, about 13,000 lines, are not counted.

Before grouping, 3.8 % of the lines are in modules loaded only to reach the first checkpoint.
The opening and the recurring cycle share modules accounting for 86.1 % of the lines.
These percentages count the dependencies of [`lin3c5_end`](proof/c5_armed_to_end.v#L261) for the opening and of the four modules in the table in section 3 for the cycle.

The proof was written by AI agents. Names are stage numbers, not descriptions. The first release (v1.0.0) had about 753,000 lines in 8,749 files;
unused parts, copies of the same argument and repeated headers have been removed since, the run is now evaluated only up to the opening of level 4, and small files were merged. The three conclusions about the machine are unchanged.

## 6. Where to start reading
1. Start with the [statement file](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v) beside this folder. It checks the twelve transitions, the blank tape and the definition of halting. It proves `nonhalt` by [`lin3ybc_final.never_halts`](proof/lin3ybc_final.v#L35) and prints the assumptions.

2. [`lin3ybc_final`](proof/lin3ybc_final.v) (file `proof/lin3ybc_final.v`) gives the starting condition, the four-level cycle and the conclusion `never_halts`.
3. [`lin3c5_end`](proof/c5_armed_to_end.v#L261) reaches the first checkpoint. [`lin3v11_rear`](proof/v06_to_x47_face.v#L132) defines the condition and takes it to the next pinch.
4. [`lin3xy4_cut.row_stateC`](proof/xy2_to_xz1_pass.v#L1218) gives the split of a row. Then the step theorems in the table of section 3.

The machine type, the step relation and halting are BusyCoq's own definitions (`TM.v`, `BB62.v`, `Individual62.v` in `verify`).

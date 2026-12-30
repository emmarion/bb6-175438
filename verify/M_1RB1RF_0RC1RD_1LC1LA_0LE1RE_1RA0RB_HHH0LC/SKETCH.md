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

**Tape width.** Every step moves a cell from one side of the head to the other. For any run, we can choose cuts at the start and end that remove the same total number of cells and leave the same two infinite tails ([`lin3e107_cons.common_tails`](proof/lin3e107_cons.v#L19)). This gives one width calculation for every stack ([`lin3e107_cons.conserve_CHr`](proof/lin3e107_cons.v#L79)).

**Registers leave registers behind.** A register ends by running out or by meeting the remains of an older one. What stays on the tape is a pattern
of gaps, and later registers run into it. Such a leftover, met again and again by the registers below it, is a **row**.

**Levels.** The run builds a stack of rows, turns round, and starts a deeper one. One round of this is a **level**. The numbers grow like
4^P, where P itself grows exponentially with the level: for row j of level k (section 4), P is about 245·4^(k+j). At level 6 it is already a million, so simulation reaches only the first few levels.

## 3. The induction
The key is to recognize a point in the run where the first short stack and every later stack give the **same condition**.
Coq checks the run from the blank tape to the opening of level 4 ([`lin3z10_open4.blank_open4`](proof/lin3z10_open4.v#L12)).
The first child and the first line take the machine from there to the contact near the end of level 5
([`lin3c5_end.first_rear`](proof/c5_armed_to_end.v#L64)). That is the first induction checkpoint.

At checkpoint j we have just reached the rear of the stack on the line at level 5 + 4j.
The condition [`lin3ybc_final.checkpoint`](proof/lin3ybc_final.v#L13) is [`lin3v11_rear.rear`](proof/v06_to_x47_face.v#L65) with the parameters of the coming pinch.
It describes the tape, the register remaining at the rear and inequalities on sizes. Any configuration satisfying
those conditions works. In particular the proof can forget how the earlier levels reached it.

Theorem [`lin3ybc_final.cycle`](proof/lin3ybc_final.v#L15) takes the machine from any such state to the next checkpoint in a positive number of steps.
Here k = 6 + 4j. An ordinary entry, [`lin3v05_end.entAt`](proof/e623_to_w03_size.v#L331), gives the form of the tape and room for the register to run.

| level | part of the run | result | theorem |
|---|---|---|---|
| k−1 | finish the line | ordinary entry to k | [`lin3v11_rear.enter`](proof/v06_to_x47_face.v#L99) |
| k | pinch | ordinary entry to k+1 | [`lin3ze1_level.level_wide`](proof/xz1_to_ze1_level.v#L241) |
| k+1 | fold | ordinary entry to k+2 | [`lin3ze1_level.level_wide`](proof/xz1_to_ze1_level.v#L241) |
| k+2 | child | [`lin3x32_frame.lineEntry`](proof/ex1_to_ya1_cond.v#L94) for k+3 | [`lin3ya4_cover14.step_child`](proof/xz1_to_ze1_level.v#L210) |
| k+3 | line up to contact | next checkpoint | [`lin3yb7_step.to_rear`](proof/xy1_to_yb7_step.v#L164) |

The two pieces of a line at opposite ends of the table add up to one level. The distance from one checkpoint to
the next is four levels. The first cycle uses exactly the same proof as all the others. The child passes the line
the register that actually remains and a range for its height. The line uses those data directly.
The first checkpoint follows from the blank tape by [`lin3c5_end.from_blank`](proof/c5_armed_to_end.v#L76). BusyCoq's `progress_nonhalt`
then turns the cycle into nonhalting.

**Why the period is 4.** At the start of a level the head stands between a stack of blocks on its left and, on its right, a long blank gap followed by the
remains of a register. Two parities decide how the level ends. One is the parity of k, which selects one of two forms of the left side ([`lin3e96_ind.DthAt`](proof/e74_to_e96_ind.v#L341)). The other is
the parity of the number of blocks. Put m = k−3. A regular opening has
92·Lp(m)+27−⌊m/2⌋ blocks ([`lin3e137_cnt.cnt_half`](proof/e137_to_e293_walk.v#L40)). The irregular
opening skips the first. This gives the initial counts 487 and 1,957
([`lin3e137_cnt.opening_counts`](proof/e137_to_e293_walk.v#L68)). The blocks are used up in pairs, so
one or two are left at the end. For a regular start, one is left exactly
when k mod 4 is 3 or 0 ([`lin3f02_child.left_one`](proof/e122_to_i44_rear.v#L508)).
- **pinch**: two blocks are left; **fold**: one is left, in the other form.
- **child**: one is left, in the pinch's form. A new register, the child, then runs in front of an older one that is still suspended ([`lin3f02_last.tail_child`](proof/f02_to_f02_last.v#L62)).
  The next start is therefore irregular: it has one block fewer ([`lin3e137_cnt.irr_less`](proof/e137_to_e293_walk.v#L56)), and right of the gap stand a frozen register and what the child left.
- **line**: the level with that irregular start. The missing block changes the count from two left to one ([`lin3v20_room.left_irr`](proof/i38_to_x03_budget.v#L66)), and the level ends in the regular shape.

**Why start with two short levels?** Level k has k−4 rows above the root. Level 4 has none, level 5 one and level 6 two.
For instance, a row at date 49 with deadline 50 can take only one more ordinary visit. A proof using several spare visits would fail here.
Section 5 gives the opening argument. Once it reaches the first checkpoint, even the pinch at level 6 and fold at level 7 use the general step.

## 4. Why a level always succeeds
A level is taken apart into three questions, answered separately and then composed.
- **The stop.** Both origins compare their first amount with the same five thresholds, giving six cases ([`lin3e787_stop.pick`](proof/e20_to_xh4_ser.v#L21), [`lin3e787_stop.price_spec`](proof/e20_to_xh4_ser.v#L54)). Pinch and fold always have a stop with a law ([`lin3ya5_stops.reg_stop`](proof/v20_to_ya5_stops.v#L919)). The first case in [`lin3ya5_stops.price_cases`](proof/v20_to_ya5_stops.v#L851) stops before the first placement. Two more stop at the placement or just before the merge. In the other three cases a paid merge exposes the returned slot. If the next crossing succeeds, it reaches a second placement with the same saved gap. Those three cases in [`lin3e787_after.run_after_first`](proof/e450_to_xw2_fold.v#L201) and the full ascent ([`lin3e610_place.shift_return_word`](proof/e488_to_e607_rise.v#L190)) share this path ([`lin3e369_cycle.through_slots`](proof/e227_to_e373_lift.v#L203)).
- **The root.** At the first unpaid date C, the root either keeps its slot or makes one more placement. Only that placement can give the first row above it another visit. The same rule covers lines, pinches, folds and children, with the head digit and margin as parameters ([`lin3ya6_miss9.return_root`](proof/xv5_to_yb1_mroot.v#L548)).
- **The rows** above the root: the hard part, described below.

**The numbers of a row.** Level k has rows j = 0, ..., k-5 above the root. A row receives visits from below.
- The row stores a list of numbers, changed by each visit; a **marker** is a position in that list. The **price** after u visits is the number at marker u/2 (rounded down).
- The **toll** is a fixed amount for the row's register size P, (32·4^P - 9P - 20)/3. It is the blank space used up when a visit is paid in full.
- The **date** is the first u at which the price passes a fixed ceiling, a little under 4^P/4, or the **deadline** if that comes first.
- The root gives row 0 its deadline. If row j stops at d, row j+1 receives one visit per complete block of four after date 9. Its deadline is ⌊(d−9)/4⌋. The proof uses this recurrence from the first row on ([`lin3e653_start.dueAt`](proof/e445_to_i49_final.v#L151), [`lin3e653_start.stopAt`](proof/e445_to_i49_final.v#L156)). The level k and row index j determine all these numbers.

After h visits the row has made exactly ⌊h/2⌋ writes. Its first slot is occupied
at even dates and empty at odd dates. This gives the entire list after the next
visit ([`lin3e569_track.onLedger`](proof/e540_to_e559_prefix.v#L38)). At an even date h a paid reset consumes the
last write and leaves ⌊h/2⌋ entries with both slots empty. The caller accepts the
actual payment v. Of v+2 cells, the contact consumes two and the remaining v
form the gap ([`lin3e570_lift.reset_slots`](proof/e270_to_e615_leaf.v#L367), [`lin3e583_four.short_slots`](proof/e270_to_e615_leaf.v#L835)).

**The low digits of a price.** Count depth i from zero at the root. Row j above it has depth j+1.
Write P for the register size at this depth. It becomes 4P+8 at the next depth.
The proof keeps one small signed integer c for the low digits of the price ([`lin3e39_inst.cT`](proof/e39_to_w48_pow.v#L60)).
On moving up one row it becomes 10c+18P+17. To see why, write L(n) = 1+4+⋯+4ⁿ.
The child terms 2L(2P+4)−8L(2P+3) give exactly 2. The remaining large term, −64·4^P, vanishes in every window used here ([`lin3e39_sz.CON_PL`](proof/e38_to_e239_charge.v#L98), [`lin3e39_inst.res_tower`](proof/e39_to_w48_pow.v#L69)).

On row j the landing target is exactly −c−3P−9 ([`lin3e267_law.target_exact`](proof/e39_to_w48_pow.v#L202)).
The descriptor stores just the level k and the depth ([`lin3e41_tow.ldat`](proof/e39_to_w48_pow.v#L133)).
On row j above the root it uses h = k+2j+7 and reads c modulo 4^(h+1)
([`lin3e41_tow.dh`](proof/e39_to_w48_pow.v#L139), [`lin3e41_tow.dc`](proof/e39_to_w48_pow.v#L140)).
The same induction gives 3h+4 ≤ P and 3P ≤ T for its target T. These inequalities leave room for the shorter child. Every price with this residue has a valid starting window, so the row law needs no comparison of descriptors between the two stacks ([`lin3e270_range.target_bounds`](proof/e39_to_w48_pow.v#L431), [`lin3xw4_res.row_layout`](proof/xe2_to_xy4_adic.v#L74)).
At visit u, marker j ≤ u has u−j plain factors. Its price agrees with c in its last a base-four digits
when a ≤ 8·2^i·(u−j) and 2a ≤ [`lin3e35_kap.PbK`](proof/lin3e35_kap.v#L178) k ([`lin3xw7_clock.price_digits`](proof/f57_to_xw7_clock.v#L173)).
This one calculation gives the separation from the toll and handles the two prices used to compute a fee.

**Turns and the root.** A level advances in turns; in each turn the head brings one number to the rows on its right. A charge grows by a constant factor with every turn, and the **last turn** is the
first one at which it has reached its bound, so that another regular turn is no longer guaranteed ([`lin3e699_guard.lastTurn`](proof/e270_to_e615_leaf.v#L1065)); what follows is the stop. The **root** is the lowest and smallest of these
rows, the one that every turn meets first. On turn C it takes the price at marker (C+1)/2, rounded down ([`lin3e259_index.markerAt`](proof/e237_to_xx0_contact.v#L342) and [`lin3yb1_mnum.lx`](proof/lin3yb1_mnum.v#L19)).
Its date is the first turn at which its price is above its ceiling. A root is called **empty** when this date is even and its price is then at most AP,
about 8·4^P ([`lin3h68_root.rootEmptyL`](proof/e445_to_i49_final.v#L502)). This price exceeds the date ceiling but falls short of the toll of about 10.7·4^P. The word does not mean that nothing is stored in it. Paid and empty are not the only cases.
This is for regular starts; the line has its own versions.

**Two crossings.** For two of the six stops, `CrossTwo` and `CrossFour`, the slot occurs one or three pairs after the start of the turn. Counting from the fourth pair gives the shorter crossing two extra turns. This gives a common calculation for both crossings on all three routes ([`lin3yb3_site.cpTurns`](proof/v20_to_ya5_stops.v#L518), [`lin3ya5_stops.price_cases`](proof/v20_to_ya5_stops.v#L851)). Both origins also use the same short merge ([`lin3xh4_ser.merge_series`](proof/e20_to_xh4_ser.v#L540)). Let D be the deficit and X = 4^PK(k), where [`lin3e35_kap.PK`](proof/lin3e35_kap.v#L179) gives the width.
For either pair the price at a full merge determines the stop and gives 15D ≤ 352X
([`lin3v04_band.full_merge`](proof/e20_to_xh4_ser.v#L242)). A short merge gives 352X < 15D ≤ 480X ([`lin3xu9_site.merge_window`](proof/xu9_to_ya5_site.v#L373)).

**The final visit.** Moving two pairs forward removes two turns of
PK(k)+3 cells each. The older word adds back that width. Before the head
charge, the register has the width at the first pair or one more cell.
This works for a pinch, a fold and a child. The choice of stop is
independent of the way the return is read ([`lin3xs4_stop.widthAt`](proof/e768_to_ya5_kstop.v#L217),
[`lin3ya5_stops.route_cases`](proof/v20_to_ya5_stops.v#L901), [`lin3xs4_stop.regular_pass`](proof/e768_to_ya5_kstop.v#L286), [`lin3yb3_kid.child`](proof/v20_to_ya5_stops.v#L799)).
Begin just before the shift at either origin. The same six price intervals
then apply to both. A full second merge and a third crossing leave exactly
the same older word behind the trail. Its side can be chosen before the
rest of the tape is supplied ([`lin3xt6_three.older_read`](proof/h96_to_xt6_three.v#L177)).
This includes the first crossing at level 4 and the one at level 5.
The full fourth merge lands at the first pair of the next date. Its age
is exactly the age at that pair. If j is the last date and e is the extra
width, then j is q or q+1 and 2j+e ≤ 2q+2. In particular e vanishes
on a full merge ([`lin3xs4_stop.finalVisit`](proof/e768_to_ya5_kstop.v#L278), [`lin3xs8_stop.full_visit`](proof/ex1_to_ya1_cond.v#L193),
[`lin3ya5_stops.stopping_date`](proof/v20_to_ya5_stops.v#L913)). The rear of a walk from u always has
j−u+1 saved positions. Its newest gap depends only on j.
The walk therefore uses one reading rule for both stops
([`lin3xs4_stop.stopAt`](proof/e768_to_ya5_kstop.v#L198), [`lin3xt2_prod.WalkG`](proof/e768_to_ya5_kstop.v#L342)). The route already bounds the register and the head charge. Apply the
same height estimate at the last date and pass its conclusion directly
to the reader ([`lin3w11_size.available`](proof/ex4_to_xp0_read.v#L205), [`lin3xs4_stop.regular_pass`](proof/e768_to_ya5_kstop.v#L286),
[`lin3xt6_reg.meter_read`](proof/e768_to_ya5_kstop.v#L171)).
On a full fourth merge both origins make two visits. The pass records
the actual landing together with its reading. A child starts on that tape.
The other three routes take the next step with their chosen meter
([`lin3xt6_reg.full_pass`](proof/e768_to_ya5_kstop.v#L147), [`lin3xs8_stop.full_siteR`](proof/ex1_to_ya1_cond.v#L153)).

**What to keep from a row.** Let u be the date of a row and m its deadline. When u = m the row is **tied**.
If u < m and the price has reached the toll, the row is **paid**. Both cases retain the original slot at u.
In the unpaid case, one more visit leaves a replacement slot at u+1. It may also send a visit to the next row.
This is a **carry**. The price at u determines which slot the row keeps.
A request from below for an extra visit affects how that slot is read on the way back.
The same choice supplies the visit, the slot and the reading rule
([`lin3xz1_state.prepared`](proof/xy2_to_xz1_pass.v#L565), [`lin3xy2_rows.choose`](proof/xy2_to_xz1_pass.v#L677)). It tells the next row whether to make one more visit.

The ordinary stack and the line use one stopping rule. Divide the starting mass by c,
where c is 1 on the ordinary stack and 16,336 on the line. A row stops at the first
price past its ceiling or at its deadline. Equivalently, the mass in ordinary units
reaches c times the threshold, or the deadline arrives ([`lin3e653_start.stop_spec`](proof/e445_to_i49_final.v#L157)).
A single comparison gives the paid prefix and the price at an early stop
([`lin3xz1_state.at_stop`](proof/xy2_to_xz1_pass.v#L504)). A slot saved at the deadline can be read at once.
An earlier slot can be advanced to the deadline by ordinary turns. This works even if the replacement
at u+1 is already at the deadline. A single gap preserves the side of entry and
sets the residue. Both sides therefore use the same rule for reading the slot
([`lin3xx3_fit.gap_step`](proof/exi_to_xx3_fit.v#L197), [`lin3ya4_miss1.slot_both`](proof/h95_to_xx3_read.v#L266), [`lin3xy0_link.read_slot`](proof/e764_to_ya6_gone.v#L201)).

**Where a carry can go.** A carry requires u divisible by 4 ([`lin3zg_free.carries`](proof/xy2_to_xz1_pass.v#L289)).
A tied row can always pay the toll. The first row stops before its deadline, and
a subsequent row that ties inherits enough from the preceding row's price
at the first multiple of four at or after its stop ([`lin3xz1_pass.marks`](proof/xy2_to_xz1_pass.v#L798)). The last row stops at 49. If it has a predecessor, its
deadline is also 49 ([`lin3xw7_top.dates`](proof/exv_to_exv_dates.v#L75)). At level five the direct first-row
price estimate pays for the last row ([`lin3xz1_state.at_stop`](proof/xy2_to_xz1_pass.v#L504)). Thus every
unpaid row has a later deadline and a successor. When it carries, the successor
can also accept the extra visit. The mass at each marker is its gain times a term of the
same recurrence ([`lin3w11_rows.account`](proof/e726_to_xu2_inst.v#L27)). At visit 4t, marker 2t on the sending row
corresponds to marker zero at visit t−3 on the next row ([`lin3xz1_pass.adjacent`](proof/xy2_to_xz1_pass.v#L741)).
On the root the same calculation uses visit 4t−1. The opening payment there contains
two plain factors, one fewer than on each later row ([`lin3exv_rows.four_exact`](proof/e726_to_xu2_inst.v#L108)).
This also gives a common bound at the last root call ([`lin3exv_dates.cap_root`](proof/exv_to_exv_dates.v#L151)).

To compare prices, let X = 4^P. Divide the mass (λ−1)x + κ by (λ−1)X.
The resulting quantity grows by a factor between three and four at the link.
To see why, put m = λ(4λ−3) and S = (4λ+1)(m+1). Then S(λ−1) = m²−1.
The gain in the row budget splits into the same two terms as in the price calculation
([`lin3e302_positive.factor_product`](proof/e237_to_xx0_contact.v#L663)). They are S·(128X(λ−1)−1) and 2048X²(m−1)−1.
Each retains at least seven eighths of its leading term, respectively 128Xm² and 2048X²m.
Together they retain 49/64 or more, enough for the three quarters we need
([`lin3e302_positive.gain_band`](proof/e237_to_xx0_contact.v#L685), [`lin3exv_law.price_band`](proof/exv_to_exv_law.v#L25)).

The opening uses the same two factors with λ = 256 and X = 16t⁴, where t = 2^P0K(k).
The token contributes 17(20t+1)(480t²−1). Bounding the two cubics together gives
bounds of degree fifteen in t ([`lin3e309_factors.price_factor`](proof/e237_to_xx0_contact.v#L753), [`lin3e309_factors.price_bounds`](proof/e237_to_xx0_contact.v#L762)).
In the low digits t vanishes. Both corrected factors reduce to −1 and the token
contributes −17 ([`lin3e302_positive.pair_mod`](proof/e237_to_xx0_contact.v#L672), [`lin3e495_res.upper_mass`](proof/e495_to_e498_short.v#L283)).
Scaling the opening mass and the limit by nonnegative integers compares their ratio
directly ([`lin3e547_amount.start_band`](proof/e311_to_e525_entry.v#L403), [`lin3i04_start.sharp_limit`](proof/lin3i04_start.v#L12), [`lin3i20_start.mass_above`](proof/lin3i20_start.v#L7)).

For any input from zero through the child's minimum required amount,
the new mass is at most 90λ′X in the parent's units ([`lin3e311_kappa.small_input`](proof/e305_to_e311_small.v#L26)).
At the upper endpoint a single unit of incoming mass suffices to start the child
([`lin3e644_floor.level_floor`](proof/e445_to_i49_final.v#L80)). At zero this bounds the new offset.
One induction on κ therefore covers every row, including the root
([`lin3i23_rows.small_offset`](proof/e318_to_i23_rows.v#L866)). It changes the scaled price x/X by at most
one eighth. Thus if the sender has passed its ceiling, x/X ≥ 1/8 and the
next row has at least 3/8 − 1/8 = 1/4 of its scale at marker zero
([`lin3exv_edge.next_floor`](proof/exv_to_zg_exit.v#L115)).
Each successive marker is worth at least three times as much. By marker 4 the row can pay the toll
([`lin3xy2_rows.tie`](proof/xy2_to_xz1_pass.v#L609)).

**Why the walk closes.** The next row supplies the tape it leaves on return
and the tape after one more visit if its caller requests it. The parent uses
the same choice for the forward walk and the returning head.
A single induction gives both walks and the bound on growth
([`lin3xz1_pass.stack`](proof/xy2_to_xz1_pass.v#L847)). It starts from the rows present at the tenth visit at the top
([`lin3e623_top.from_root`](proof/e573_to_e601_four.v#L357), [`lin3h53_stack.layersAt`](proof/e415_to_e415_join.v#L225)).

A parent takes nine visits to open a child and four for each visit the child makes.
Thus the tenth visit at the contact row sets the date 13·4^a−3 for a row with
*a* rows above it ([`lin3xw3_top.start_S`](proof/e270_to_e615_leaf.v#L590)). The scheduled prices pay for all
the visits up to that date ([`lin3e623_top.budgets`](proof/e573_to_e601_four.v#L281)).
Saving a row means that its tape is in place and its caller has reached the
corresponding date ([`lin3e636_base.overV`](proof/e235_to_x75_room.v#L418)). Each call adds one such condition
([`lin3e623_top.descend`](proof/e573_to_e601_four.v#L315)). The return reads them in reverse order.
At visit u, only markers
through ⌊u/2⌋ can occur on the tape. A row therefore needs a single bound on visits
([`lin3x17_row.rowPrefix`](proof/e595_to_e595_mass.v#L30)). The same tests certify its markers and consecutive pairs for
both starting masses ([`lin3ex6_wave.carried_ok`](proof/ex6_to_ex6_wave.v#L180), [`lin3ex6_wave.carried_hit`](proof/ex6_to_ex6_wave.v#L187)). Each child
starts above its minimum by the same argument ([`lin3e644_floor.level_floor`](proof/e445_to_i49_final.v#L80)).
The same induction pays for the first ten visits at the top on both paths
([`lin3e648_mark.inward`](proof/e573_to_e601_four.v#L94)). The marker tests still apply after that fixed schedule
whenever the price is below the ceiling ([`lin3ex6u_c_h50_bridge.fund_through`](proof/e415_to_e415_join.v#L40)).
This funds the last visit before the stop. At even date i, the prices
at i and i+1 belong to the same column, i/2. Together with the price
at i+2 they pay for a return. The first merge and placement use column
zero. Each later block of four visits uses the same test on its last
three prices ([`lin3ex6u_c_h50_bridge.rect_pair`](proof/e415_to_e415_join.v#L63), [`lin3i13_top.pair_plan`](proof/e724_to_xv5_poly.v#L230)).
The amount sent on the first request starts the next row. Each later
request applies the same update as that row's clock ([`lin3e570_ready.stream_law`](proof/e270_to_e615_leaf.v#L415)).
Both walks use these same descriptors and amounts
([`lin3e588_cost.rD`](proof/e573_to_e601_four.v#L33), [`lin3e588_cost.rowValue`](proof/e573_to_e601_four.v#L34)).

**The first call.** Before and after the first child, each turn has the same three
possibilities ([`lin3e540_visit.routeAt`](proof/lin3e540_visit.v#L40)). A short exit and a contact both increase
the height. If a nonempty sequence ends at its starting height, its first turn must be an ascent
([`lin3e565_chain.flat_step`](proof/e560_to_e565_chain.v#L27)). At height zero a plan therefore needs only
the ascent rule, even when the plan is empty ([`lin3e636_base.run_plan`](proof/e235_to_x75_room.v#L398)).
The two paths use the same plan with different fees ([`lin3e540_visit.rowStep`](proof/lin3e540_visit.v#L27),
[`lin3e583_pass.rowPlan`](proof/e270_to_e615_leaf.v#L164), [`lin3h20_cycle.root_turn`](proof/e407_to_e490_ten.v#L184)). Only execution needs
the remaining gap g. Both paths keep g + 2·4^(s+3) ≥ 3·4^i at height s
with reserve i ([`lin3e532_budget.creditAt`](proof/e311_to_e525_entry.v#L221)). A rise to e with e+3 ≤ i
can spend up to 4^(e+3) and keep this bound. On a line the fee is at most
16·4^e ([`lin3e532_budget.spend`](proof/e311_to_e525_entry.v#L226), [`lin3h13_start.line_spend`](proof/e235_to_x75_room.v#L181)).

A short exit leaves the root at date 4 with a refreshed token
([`lin3e559_return.clear_request`](proof/e407_to_e490_ten.v#L353)). Seven more turns put it at date 11, with one
placed row above it. Three ordinary turns on each side of a single carry
at date 7 account for all seven turns. The root uses the same list of writes
and ordinary update as every later row ([`lin3h15_e504_update.root_ledger`](proof/e495_to_e498_short.v#L91),
[`lin3e570_quiet.quiet_step`](proof/e270_to_e615_leaf.v#L204)). Its multiplier gives the same residue modulo
four on either path. The ordinary row argument therefore applies to all
its saved gaps ([`lin3e735_plain.plain_root`](proof/e445_to_i49_final.v#L611), [`lin3e735_plain.saved_gaps`](proof/e445_to_i49_final.v#L618)).
Together with the three initial ascents, these visits prepare the same
first call for both starting masses ([`lin3h17_e595_handoff.seven_calls`](proof/e407_to_e490_ten.v#L275),
[`lin3h56_five.root_seed`](proof/e415_to_e415_join.v#L264)).

The short row determines the price of the return. For q = 1 + (4P+8), its
reading I satisfies 4^q ≤ 2I ≤ 4·4^q and its mass is at most 8·4^q. The
enclosing calls preserve that register. These bounds pay for both exits
([`lin3h56_five.short_price`](proof/e415_to_e415_join.v#L250)). At the preceding
contact on the irregular path the deficit lies between half and three halves
of the threshold, enough to price the saved token ([`lin3h10_token.frozen_price`](proof/e242_to_f44_endv.v#L464)).

**Calls on a line.** The root calls the next row on turn 2D+3 for even D. The turn and the price bound determine
what it can pay. The refund determines the row it leaves ([`lin3h18_cycle.call_row`](proof/e407_to_e490_ten.v#L58), [`lin3h18_cycle.after_call`](proof/e407_to_e490_ten.v#L48)).
At call u put D = 2u+4. On either line the whole row at turn 4u+11 is
`rowD k D tail`, with fields `lastRow k D (refund k (D−2))`.
The payment rule gives the exact row after the call for any result
returned by the child, even if its suffix has changed ([`lin3h18_cycle.call_data`](proof/e407_to_e490_ten.v#L75),
[`lin3e674_root.walk_root`](proof/e235_to_x75_room.v#L521)). Three ordinary visits
bring it to the next call. For the last interval, use just the visits
before the stopping date. The same formula works for zero through three
visits ([`lin3x03_quiet.quiet_bill`](proof/e407_to_e490_ten.v#L143)). A call followed by this many visits
advances either walk. With three visits the proof reaches the next call
([`lin3e786_clock.walk_to`](proof/e556_to_i44_tape.v#L867), [`lin3e786_clock.before_call`](proof/e556_to_i44_tape.v#L893)). On both stacks the walk from
the tenth visit finishes the last call and all remaining quiet visits.
The root reaches C with the actual tape returned by the row above it
([`lin3xz1_pass.through_root`](proof/xy2_to_xz1_pass.v#L906)).

For a saved token G, let C be the child's place and u the amount sent.
The saved gap loses at most 4^(C+1). The bill costs at most another
8·4^(C+1) and exceeds any increase in the saved gap. Thus
G − 9·4^(C+1) ≤ u < G ([`lin3e560_gap.saved_interval`](proof/e270_to_e615_leaf.v#L432)). The short exit and
the payment at date three both give G large enough to pay the toll and
small enough for a narrow seed ([`lin3e583_nine.narrow_gate`](proof/e318_to_i23_rows.v#L101)).

At root date 11 a narrow seed is waiting on the second row ([`lin3i28_link.opening_seed`](proof/c5_to_i31_laws.v#L47)).
Let q count visits to this row before the short exit. With no intervening rows,
four visits prepare the short register ([`lin3e583_five.route_first`](proof/e318_to_i23_rows.v#L78)).
For each additional caller, the same four visits prepare a short register.
Its payment and four more visits start the child with a narrow seed
([`lin3h56_five.next_narrow`](proof/e415_to_e415_join.v#L307)). This takes nine visits, then four per visit
to that child, and three more to prepare for the exit. This replaces q by
9 + 4q + 3. With M = k−5 intervening rows, q is therefore 8·4^M − 4.

The induction follows both payments through the same callers
([`lin3e623_top.descend`](proof/e573_to_e601_four.v#L315)). Each caller can take one step or handle
a request for a token. A request fixes the waiting tape for any token
that may return. The payment itself selects the token and the suffix
([`lin3e636_base.issue`](proof/e235_to_x75_room.v#L387), [`lin3e636_base.serves`](proof/e235_to_x75_room.v#L393)). An ordinary caller
prepares for three visits and carries the payment on the fourth.
The root pays first and uses three ordinary visits to reach the next call
([`lin3e636_base.parent_issue`](proof/e235_to_x75_room.v#L444), [`lin3h52_chain.root_issue`](proof/e415_to_e415_join.v#L183)).

The first payment occurs at root date 11 + 4q. At the exit height E,
the reserve i ≥ E+3 leaves at least 4^(E+3) cells of the gap
([`lin3e599_cross.cross_budget`](proof/e311_to_e525_entry.v#L892), [`lin3i28_link.charged_pay`](proof/c5_to_i31_laws.v#L75)).
The payment buys four more visits on the last row, hence 4·4^M on
the second row. The new child starts at q + 1 + 4·4^M = 12·4^M − 3.
It takes two visits to prepare a pair, a third to obtain the second
payment, and seven to finish. Its tenth visit puts the second row at
13·4^(M+1) − 3 ([`lin3zh2_arm.ten_base`](proof/e573_to_e601_four.v#L199), [`lin3i41_tenc.ten_closedF`](proof/ex6u_to_xz5_up.v#L83)).

**Growth.** A row with deadline m and width P receives credit m(P+4).
The next width is 4P+8, so a child visit costs exactly 4(P+3).
At date u the next deadline a satisfies 4a+8 ≤ u, even at the root of a line.
The return needs at most m+1−u passes of width P+3. Together these leave
at least seven passes for the reader, including one extra root pass ([`lin3v06_grow.charged`](proof/e556_to_i44_tape.v#L1179)).
Each reading spends at most the difference between its credit and that of the next row
([`lin3xz1_pass.charge`](proof/xy2_to_xz1_pass.v#L725)). The differences add up to the first credit minus the last.
For example, [`lin3ze1_cover.to_site`](proof/xz1_to_ze1_level.v#L52) bounds the total growth on the ordinary stack by nine times the top width.

**How a child starts the next line.** The stop applies to any root that the child can sweep over,
whatever the rest of the tape ([`lin3ya5_stops.rear_stop`](proof/v20_to_ya5_stops.v#L925)). The child and
the reader see the same incoming word ([`lin3w37_chain.atReturn`](proof/e768_to_ya5_kstop.v#L998)).
The rest of the proof needs only this word and the resulting state.
All child exits
measure the register from the first pair. Each saved marker costs
4·PK(k)+11 cells. Four ordinary turns cost 4·PK(k)+12. Adding j−q
to the head charge therefore makes the total independent of j
([`lin3yb3_kid.child`](proof/v20_to_ya5_stops.v#L799)). A late root can give the first row above
it an extra visit ([`lin3ze1_cover.to_site`](proof/xz1_to_ze1_level.v#L52)). The reading of that first row then gives a stronger lower
bound on the returning register's height. This lets the child read the whole stack from row zero
([`lin3ya4_list1.rows_C`](proof/xz1_to_ze1_level.v#L113)). The result is combined with the root and stop in [`lin3ya4_cover14`](proof/xz1_to_ze1_level.v#L201).

For k = i + 6, put F = 4^(4+i) and let T be the register size of the contact row.
Then 3T + 8 + 8F = 736F² ([`lin3v05_band.centered`](proof/e623_to_w03_size.v#L188)). On the next level F quadruples,
so the new size is 16T + 40 + 32F ([`lin3v05_band.top_facts`](proof/e623_to_w03_size.v#L214)). The same equation controls how much tape can remain
after a contact at either end ([`lin3v05_end.end_facts`](proof/e623_to_w03_size.v#L314)).

There is a useful way to estimate the height after many rows. A width P becomes 4P+8, a gain of
3P+8. The corresponding height gains 3P+9. Their difference thus increases by exactly one per row
([`lin3i25_sizes.farE_balance`](proof/e415_to_e415_join.v#L373)). The final height alone determines the reserve
needed for the inward trip ([`lin3i25_band.irrBand`](proof/e415_to_e415_join.v#L414)).
The proof uses the resulting interval for the height
([`lin3v17_lsize.handWin`](proof/ex1_to_ya1_cond.v#L45)) to pass from the child to the line. This interval gives the opening bounds and the length of tape that can remain after the next contact ([`lin3v17_lopen.hand_bounds`](proof/ex1_to_ya1_cond.v#L66)).

Count the ordinary rows from the first child at j = 0. As the width P
increases by 3P+8, the contact height H increases by 6P+17. Therefore
H + 3P₀ + 1 = 2P + j at every row, where P₀ is [`lin3e35_kap.P0K`](proof/lin3e35_kap.v#L177)
([`lin3e684_depth.height_line`](proof/e235_to_x75_room.v#L547)).

## 5. General laws and computation
- **In the cycle, by general laws.** The transitions in section 3 work for every cycle index, beginning with zero.
  The following are some of the ingredients.

  - In a crossing, write v(r) = 255r + c for the shifted value of each entry. Neighbors satisfy 256v(s) = 1021v(r).
    The new entries are 256r + c, with one extra entry 1021r + 4c from the last r ([`lin3e18_geo.geo_trace`](proof/lin3e18_geo.v#L22)).
    Their shifted values increase, so the first floor and the last ceiling control every gap ([`lin3e18_inv.crossed`](proof/d0_to_e18_cycle.v#L729)).
  - The sizes of the registers follow one identity. If P = PL(k,i), then P + 2L(i) = 46L(k−1+i) + 12 ([`lin3e38_lvl.PL_fam`](proof/e38_to_e239_charge.v#L16)).
    Removing an initial D decreases the block index and the cell count by one each. After the leading digits are known, only a short suffix determines the excess of cells over digits ([`lin3e35_kap.pad_digits`](proof/lin3e35_kap.v#L34), [`lin3e35_kap.center_cells`](proof/lin3e35_kap.v#L54)).
  - One reader keeps the h base-four digits immediately above the units place of T and the entire quotient ⌊T/4^(h+1)⌋ ([`lin3z09_word.digits_eq`](proof/lin3z09_word.v#L96)). The climb requires that quotient to be zero or one. Both landings read the same digits and check their own bounds.
  - A pass reads 2p+5 digits. Its highest digit is A for odd m and D for even m. The final m+6 digits fix the shorter window of m+5. The pass and the shift both use these two observations. The separate `tchk` guard ensures the full word has exactly the expected value ([`lin3e72_word.passWord_read`](proof/e72_climb_to_climb.v#L111), [`lin3e72_word.passWord_ok`](proof/e72_climb_to_climb.v#L135), [`lin3e95_odd.pass_return`](proof/e77_to_e98_inst.v#L146)).
  - For a nonempty ordinary register of n digits with value V, let W include the shifted response value and its head contribution, either zero or M = 4^(n+1).
    The shift passes the second bit of each encoded symbol to the next pair. The same reader [`lin3e19_head.rpf`](proof/e19_to_e29_pass.v#L46) serves the register response and [`lin3e17_ddj.wEof`](proof/e15_to_e17_bval.v#L383), with different endings.
    Then W + 2V + 4 = 2M ([`lin3e19_cert.head_balance`](proof/lin3e19_cert.v#L12)). If a + 2V + 4 = M, the response digits alone give exactly a ([`lin3e19_cert.read_rpf`](proof/lin3e19_cert.v#L20)).
  - In an unmarked prefix only A can reduce slack. The number of A digits is at most the length and at most a third of the digit cost. Either estimate suffices to extend an accepted suffix ([`lin3s7_blk.okGS_ext`](proof/lin3s7_blk.v#L186), [`lin3s7_blk.okW_crit2`](proof/lin3s7_blk.v#L344)).
  - A short test accepts unmarked prefixes in which each A is followed by C, D, or B and at least one more digit after that B. These neighbours supply the one unit an A consumes. Prepending such a prefix preserves or increases the slack of any accepted suffix, even a marked one ([`lin3s7_blk.gdb_prefix`](proof/lin3s7_blk.v#L461)).
  - If the A at the start of a suffix of length j fails its guard, the distance d to the next multiple of 4^(j+1) satisfies 15d ≤ 48j+24 ([`lin3e78_old.clear_ok`](proof/e21_to_e196_balance.v#L611)). Only B adds more than three to the digit cost. Except in the final position, each B adds at least 16 to that distance ([`lin3e78_old.sD_gap`](proof/e21_to_e196_balance.v#L598)).
    On the first passes, the register and its return read −s and 2s−8 modulo 4^(2k+5), where s = [`lin3e78_old.sO`](proof/e21_to_e196_balance.v#L595) k i. Multiplying by 15 rules out such a small gap for both low words ([`lin3e78_old.clear_register`](proof/e21_to_e196_balance.v#L719)). The higher digits of the return cannot change the conclusion ([`lin3e78_word.return_word`](proof/e78_to_e89_e83.v#L13)).
  - On overflow, changing the first digit from two to three adds one cell in all three encodings ([`lin3e136_frz.freeze`](proof/e136_to_e608_balance.v#L267)).
    With one head left, the same prefix appears before each of three possible trains ([`lin3e136_gap.death`](proof/e136_to_e608_balance.v#L208)).
    The incoming counter ends in two zeros and the outgoing counter in a one and a zero. The machine must have moved.
  - The width p determines the number of cycles. Write m for the lock parameter `m0`.
    Since 3p+10 = 46·4^(m+1), the
    integer part of log₂(3p+10) is 2m+7. The count is therefore
    ⌊(2p+1−⌊log₂(3p+10)⌋)/4⌋ ([`lin3e63_step.kOf`](proof/e63_to_e72_lev.v#L51), [`lin3e69_seq.kOf_val`](proof/e63_to_e72_lev.v#L393)).
    Number the opening visit zero and cycle i as visit i+1. Write a = (4^(m+1)−1)/3 and L = (4^(p+1)−1)/3.
    At visit j, the counter value x and price V satisfy 15x = (1440a+828)·16^j + 960a+312 and
    15V = 4096·16^p − 480·4^p·x − 76 ([`lin3e74_cyc.xs15`](proof/e74_to_e76_ev.v#L45), [`lin3e74_cyc.visit_price`](proof/e74_to_e76_ev.v#L103)).
    The return has V−24L+3x−320a−108 cells ([`lin3e74_cyc.visitFb`](proof/e74_to_e76_ev.v#L16)). This leaves a gap of 4+GK(m+2,j).
    Each extra cell on the first return adds one to this gap ([`lin3e74_c0.start_extra`](proof/e74_to_e91_irr.v#L104), [`lin3e76_gap.visit_ready`](proof/lin3e76_gap.v#L65)).
    The irregular start contributes at least 1000·16^p extra cells, enough to pay for the last sweep ([`lin3e121_irr.irrL_room`](proof/e85_to_e121_irr.v#L63)).
    The same rule covers each index before the stop ([`lin3e76_res.cycle_at`](proof/lin3e76_res.v#L60)).
    After one or more steps the last gap depends only on the index. The initial gap
    still matters at step zero. The history stores the gap of each visit directly
    ([`lin3e76_res.history`](proof/lin3e76_res.v#L51), [`lin3e76_res.to_stop`](proof/lin3e76_res.v#L71)).
    Write X = 16^p. If 2j+m+4+d ≤ p, the gap GK(m+2,j) is at most 256X/4^d ([`lin3e76_gap.GK_room`](proof/lin3e76_gap.v#L50)). Let k be the cycle count. At the last wake gap take d = 0 and use j = k for even m or j = k−1 for odd m. One index earlier d = 2 gives a sixteenth of this bound.
    For odd m the final pass uses index k. It reads Y = 4096X − GK(m+2,k) − 6p − 20 ([`lin3e76_odd.Yo_gap`](proof/lin3e76_odd.v#L60)).
    For even m the first landing reads 4x(k+1) + 120·4^(p−1). The low window therefore appends D to the usual counter window
    ([`lin3e76_num.tail1_state`](proof/e72_to_e76_num.v#L262), [`lin3e75_word.shifted_window`](proof/lin3e75_word.v#L170)). Its price is V(k+1). The second landing costs
    16V(k+1) + 32·4^(p−1)·(960a+312) + 76 ([`lin3e76_num.terminal_prices`](proof/e72_to_e76_num.v#L303)).
    The argument Y of the final pass lies between 145X and 512X for even m, and between 3072X and 3200X for odd m ([`lin3e76_num.Yeven_range`](proof/e72_to_e76_num.v#L362), [`lin3e76_odd.Yodd_range`](proof/lin3e76_odd.v#L78)). These estimates bound the value of the input word from below and give enough room to wake the next register ([`lin3e98_real.wake_real`](proof/e98_to_e106_ev.v#L49)).
  - At the end of an even pass put F = 4096X and let K = cntF + 3 + cellsW be the contribution of the register to the stack charge. The two register prices enter the difference between the table price t and K through Y alone. In fact 15(t−K) = 22F² − (2400a+770)F + 15Y − 1200a + 60p − 287 ([`lin3e106_ev.net_even`](proof/e98_to_e106_ev.v#L280)).
    Put q = 4p+11. The landing at gap Λ reads T = Λ − 4^(q+1) − 3q − 3. The same calculation that bounds the gaps gives 0 ≤ T < 4^(q+1) ([`lin3e109_poly.e_ratio`](proof/lin3e109_poly.v#L96), [`lin3e112_eb.even_premises`](proof/e109_to_e112_eb.v#L78)).
    Write w = 4^(m+1). The low digits satisfy 15T + 3760w + 296 ≡ 0 modulo 4096w. For a failing suffix of length j, 15d ≤ 48j+24 as above. If j ≥ m+6 then 3760w + 296 − 15d lies strictly between 0 and 4096w. For shorter suffixes put n = min(j+1, m+3). Reduction modulo 4^n leaves 296 − 15d, which cannot vanish either. This gives the ordinary suffix test and the required register word ([`lin3e122_poly.landing_clear`](proof/lin3e122_poly.v#L34), [`lin3e122_dig.LandOK_clear`](proof/e101_to_i18_meter.v#L88)).
  - The tape lists the gaps in reverse order. Each positive index i contributes four zeros and the gap GK(k,i). The initial gap either contributes visit zero or leads directly to the final block of zeros ([`lin3e78_real.visit_mem`](proof/e74_to_e96_ind.v#L63)). One loop reads the whole list and leaves the visits in increasing order ([`lin3e79_pop.visit_loop`](proof/e78_to_e89_e83.v#L83)).
  - The counter uses the same suffix test at every positive index. A failing suffix would force 15d + 348·16^i ≡ 8 modulo a power of four ([`lin3e75_word.counter_ok`](proof/lin3e75_word.v#L25)). An odd window width avoids a leading A at the last new digit. All later visits read the same window ([`lin3e75_word.wins`](proof/lin3e75_word.v#L180)).
  - A shorter register reads a suffix of the same word ([`lin3e22_climb.short_word`](proof/e22_aend_to_aend.v#L123)). At the A marker the register word is a run of D, one A and a nonempty run of C ([`lin3d20_eA.A_word`](proof/d20_to_d32_climb.v#L56)). Reading the last C at a one-cell gap and taking one more round produces BD ([`lin3d20_eA.A_marker`](proof/d20_to_d32_climb.v#L88)). This gives the first landing in P+2 rounds after the marker ([`lin3d20_eA.A_landing`](proof/d20_to_d32_climb.v#L108)). After it, each marker acts only on the numerical value and the remaining height ([`lin3e22_climb.climb_cons`](proof/e22_aend_to_aend.v#L49)).
    For width M the two possible values differ by 4^(M+1). Use the lower one until it becomes negative, then the higher one completes the remaining train. At full width the higher value is too large to be the first landing. Both widths use one induction ([`lin3xu9_res.run_width`](proof/e774_to_xu9_res.v#L693), [`lin3xu9_res.run_full`](proof/e774_to_xu9_res.v#L721)).
    The three symbols after the train leave a prefix of length L−3. The final action produces width L+3 for every total length L ([`lin3e22_aend.tail_run`](proof/e22_aend_to_aend.v#L504)).
    The two head digits also follow the same search. Changing the head adds one modulus to the price, and this difference quadruples at each step. The quantity 15T − 8·4^n quadruples too, where T is the price and n the remaining height.
    The search leaves n markers and a negative price T. If n is still P,
    the balance identity gives the initial price plus the accumulated raises.
    Otherwise the last step bounds the overshoot by 8·4^n. On a strip
    the same bound holds even when no step is needed. The final price
    and height therefore come directly from the walk
    ([`lin3xu9_mark.last_small`](proof/e702_to_xd9_head.v#L808), [`lin3xu9_cast.enter`](proof/e702_to_xd9_head.v#L1088)).
    Markers already on the left and markers encountered on this walk
    form one list. Its lower bound applies to every remaining marker
    when the train falls as a whole. On a strip both entries use the
    same last step ([`lin3xu2_row.lift`](proof/e726_to_xu2_inst.v#L287), [`lin3xu2_row.finish_strip`](proof/e726_to_xu2_inst.v#L319)).
  - The same landing and merge cover the first visits in rows 2 and 3 and the later visits ([`lin3e227_place.place_under`](proof/e227_to_e373_lift.v#L68), [`lin3e368_carry.merge_placed`](proof/e227_to_e373_lift.v#L114)). At the opening the range 2j+2 ≤ i ≤ 12k and 5j ≤ 2i+1 ensures that the token covers the cost. Once that cost is covered, the upper bound on i drops out.
    Write m = i−2j. If 2m ≤ k, a window of width k+12m+14 holds the low amount because j ≤ 2m+1. The factor 320 = 5·4³ supplies three extra base-four positions. The low 2m+3 digits give enough room to read the rest, even at m = 2 ([`lin3e509_window.sparse`](proof/lin3e509_window.v#L32)).
    If 2m > k, the price term vanishes in the ordinary window. In either case it suffices to bound the last outgoing token because the preceding ones are larger ([`lin3e509_window.lower_window`](proof/lin3e509_window.v#L122), [`lin3e221_cross.open_at`](proof/e227_to_e373_lift.v#L17)).
  - The two openings and later shifts use the same first window of width k+8m+24 ([`lin3e514_gate.factor_window`](proof/e488_to_e607_rise.v#L30)).
    The first seven digits leave a gap of at least 4⁷/5 to the next multiple of 4⁷. This suffices even at the smallest levels.
    When the low amount y is 189 modulo 256, this window and the shorter one in [`lin3e37_winc.winC_words`](proof/lin3e37_winc.v#L36) use the same two words. For register length n and window modulus M, the bounds 4n+7 ≤ 2y and 8y < M leave enough room to read y+3 and M−2y−2 and derive the other checks ([`lin3e510_cert.by_prices`](proof/e28_to_e28_merge.v#L468)).
    Both openings have a second window of width k+55 ([`lin3e498_window.choose_high`](proof/e497_to_i26_chain.v#L19)). It uses the same marker as the later charges ([`lin3e38_win.upper_window`](proof/c7_to_e531_head.v#L153)).
    Together these cover every k from 4 for the regular opening and from 5 for the irregular one ([`lin3i26_chain.open_chain`](proof/e497_to_i26_chain.v#L42)).
  - Each of the two words in an early pair already has a known width.
    Adding the two widths gives the room needed for the pair. Conserving that
    width through the transition accounts for the returned token
    ([`lin3e196_spill.first_room`](proof/e137_to_e293_walk.v#L102), [`lin3e356_width.early_width`](proof/e137_to_e293_walk.v#L984)).
  - The first marker and the first pair of prices both have the form 15y = c+87w+4^k(g+30w).
    The marker uses c = 640 and g = 3200 ([`lin3e511_top.marker_number`](proof/e508_to_e510_size.v#L399)). Six known digits suffice even at k = 3.
    The standard window of width k+5 uses weight zero ([`lin3e38_win.paired2`](proof/c7_to_e531_head.v#L186)).
    If the input is x and its mark is d then the merge reads 4(x−d)+20.
    This gives the same quotient for the two tests, both at the root and for later landings
    ([`lin3e516_checkwin.paired_digits`](proof/c7_to_e531_head.v#L91)).
    Combining two payments with weights w₁ and w₂ gives c = 3185, g = 16000 and w = w₁+4w₂ ([`lin3x15_pay.root_hit`](proof/e595_to_e595_range.v#L52)).
    If this weight vanishes modulo 4^(k+7), use zero as its representative. Otherwise its trailing zeroes give enough room to read the full amount ([`lin3x15_pay.root_fit`](proof/e595_to_e595_range.v#L24)).
    Both calculations use the same bounds for the amount, the space it takes and the words left behind ([`lin3e510_spans.two_words`](proof/e508_to_e510_size.v#L343)).
  - One landing word suffices for both the landing and the merge. A gap of at least 4j+4 below 4^(j+1) suffices for each suffix of j digits.
    At the root one first checks a short suffix. On the other rows the suffix starts empty. The same gap bound extends either one a digit at a time ([`lin3e508_dist.room_ok`](proof/e508_to_e510_size.v#L70)).
    For i = 0 the unmarked input ends in 768, the output in 3076 and the merge in 3092. For i = 2 these endings are 200, 744 and 756. For every other i they are 8, 40 and 52.
    The marked input, output and merge each have at least the scale and slack of the unmarked input. The second merge word follows by a shift and a shorter read ([`lin3e28_merge.merge_low`](proof/e28_to_e28_merge.v#L619)).
    The last paid label supplies the merge input ([`lin3e525_raw.var_merged`](proof/e39_to_e311_floor.v#L324)). With no preceding gaps,
    the labels reduce to the initial token, both at the first crossing and on later rows ([`lin3e224_cross.single`](proof/e221_to_e308_gate.v#L480)).
    Shifting the target by any multiple w of 1024 preserves these endings ([`lin3e270_land.landing_ends`](proof/e270_land_to_land.v#L25)). If X is the shifted target and c+w has the unshifted residue, the same quotient of 3P+9+c+X determines both tests ([`lin3e270_complete.paired_windows`](proof/e270_land_to_land.v#L56)).
  - Let T be the basic low amount at row index i. Starting at i = 0, its residue modulo 4096 takes nine values before settling at 1816.
    The recurrence T ↦ 10T+40 and the gaps for all three reads are checked together ([`lin3e269_low.residue_table`](proof/e39_to_w48_pow.v#L342)).
    At widths from 5 to 56 digits a gap of 228 below the next multiple of 4096 suffices. Above that range one estimate covers the landing and both price forms aT+d.
    The bounds are −10 ≤ a ≤ 16 and −88 ≤ 9d−40a ≤ 104, with a indivisible by 3.
    If px ≡ c modulo q, the distance D to a larger multiple of q satisfies pD+c = mq. Once m ≤ 0 is excluded, D ≥ (q−c)/p.
    This gives the required gap both at the root with p = 15 and at later rows with p = 9 ([`lin3e508_dist.gap_core`](proof/e508_to_e510_size.v#L40)).
    It suffices to know the shift modulo q at the scale being read ([`lin3e269_high.wide_gap`](proof/e39_to_w48_pow.v#L502)).
    For the price y = 5T+19, check the gap for y+5 at every row. At i = 0, changing the final B to C gives the ordinary read of y+1 ([`lin3e531_head.lighten`](proof/c7_to_e531_head.v#L264)). Later rows use the marked read of y+5 directly. A shift w divisible by 64 preserves the price suffix. The two word tests shift by w and −2w ([`lin3e581_gate.shifted_gate`](proof/e516_to_e581_gate.v#L163)).
    For the extra head read, replacing a final B by C or CDDD by DAAC increases the slack. The same prefix works without another gap estimate ([`lin3e531_head.fresh_head`](proof/c7_to_e531_head.v#L271), [`lin3e512_head.carry_round`](proof/c7_to_e531_head.v#L212)).
    For a marked landing, let e be the low amount plus one. The register reads the digits of ⌊e/4⌋. When e is 12, 28 or 44 modulo 64, adding four changes the final pair DA, CA or BA to CD, BD or AD, leaving ⌊e/64⌋ unchanged.
    Marking that last D preserves its digit value and increases the slack ([`lin3e581_pair.carry_test`](proof/e424_to_e580_sound.v#L53)). The walk back needs one extra round exactly in the CA case ([`lin3e272_landing.carry_walk`](proof/e272_to_e424_suffix.v#L30)).
    Shifting both ends of the first difference in the price preserves that difference. This gives the same price formula at combined weight B₁+4B₂ ([`lin3ex6_row.own_hit`](proof/ex6_to_ex6_row.v#L116)).
  - The register after a contact is described for every factor, with a head digit and without ([`lin3zg_core.touch_core_hd`](proof/e54_to_e90_res.v#L955), [`lin3zg_core.touch_core_nil`](proof/e54_to_e90_res.v#L976)).
    These results cover many kinds of object. Frozen V words and some others have proofs of their own.
  - How far a register gets is counted in one way on every kind of level. If a register passes an object of length n, then n is at most 16 times the loss of its value plus the growth of a potential that depends only on the
    register's size, head and kind ([`lin3f79_pot.Law`](proof/e131_to_f79_base.v#L62)). Such steps add up ([`lin3f79_pot.Law_trans`](proof/e131_to_f79_base.v#L65)), and each of them keeps the bound on the cells passed so far ([`lin3e758_meter.meter`](proof/e84_to_e734_frozen.v#L1039), [`lin3e758_meter.meter_move`](proof/e84_to_e734_frozen.v#L1045)).
  - What a register does with a slot of a row has one form, with the head digit as a parameter: 0 on the child, 1 on the other levels ([`lin3xu3_core.readG`](proof/f80_to_xv9_deep.v#L130)). Most kinds of slot are read by one theorem for both digits.
    This includes the slot at the bottom of the root. The same proof works behind a paid train ([`lin3ya4_miss1.slot_near`](proof/h95_to_xx3_read.v#L304), [`lin3ya4_miss1.paid_near`](proof/h95_to_xx3_read.v#L317)).
  - At the end of a train, let n be the remaining height and T the price. Each extra modulus from the head digit cancels its charge in the final value.
    Thus E = 12 − 32·afterValue(n,T) depends only on n and T. Both head positions use the same test ([`lin3e775_bill.bill_exact`](proof/e774_to_xu9_res.v#L263)).
    For a word of size p, the two readers use L(p−1) and L(p), where L(i) = 1+4+⋯+4^i. Write R for the chosen value.
    The train and word cost E + 8R + 8 together. Including the four cells at the boundary, the fee keeps its residue modulo four.
    Paying for the largest R covers both ways of reading every shorter word
    ([`lin3xu9_price.paid_gap`](proof/e702_to_xd9_head.v#L1228), [`lin3xx3_fit.paid_side`](proof/exi_to_xx3_fit.v#L272)).
  - The budget of a row, and by what factor the next row is heavier, are one formula for any factor, offset and size ([`lin3e237_budget.row_budget`](proof/e237_to_xx0_contact.v#L299), [`lin3e237_budget.next_mass`](proof/e237_to_xx0_contact.v#L316)).
  - With factor λ and offset κ the mass of x is (λ−1)x+κ. At visit u, marker j multiplies the starting mass by (4λ−3)^j λ^(u−j).
    The i-th factor has at least 8·2^i trailing base-four zeroes ([`lin3e579_speed.scale_fours`](proof/e39_to_w48_pow.v#L288)).
    At visit v ≥ u every retained marker j ≤ ⌊u/2⌋ has at least u−⌊u/2⌋ plain steps.
    When the resulting power of four fills the window, the mass vanishes there ([`lin3e695_turn.marked_age`](proof/e110_to_e766_turn.v#L76)).
    In this window mass equals (λ−1)(x−c) for the fixed residue c. Since λ−1 is odd,
    a·mass+(λ−1)y vanishes exactly when a(x−c)+y does. At the root use a = 15 and
    the price offset −15c. This proves both the aged price test and the marker test
    ([`lin3e516_digit.centered`](proof/lin3e516_digit.v#L9), [`lin3e516_digit.aged_class`](proof/lin3e516_digit.v#L39), [`lin3h16_e511_rem.paid_mass`](proof/e495_to_e498_short.v#L367)).
    The standard window is full as soon as k+2·origin ≤ 19+8d at date d
    ([`lin3h15_base.class_date`](proof/e494_to_h10_route.v#L132), [`lin3h15_e504_class.marker_class`](proof/e495_to_e498_short.v#L74)).
    The mass multiplier increases with both indices. The last price therefore bounds all the current markers and those retained from the previous visit
    ([`lin3e587_inside.fund_inside`](proof/e445_to_i49_final.v#L48), [`lin3ex6u_c_h50_bridge.rect_fund`](proof/e415_to_e415_join.v#L45)).
    Root call u occurs at turn 4u+11. Its mass comes from marker 2u+1 at the earlier visit 4u+3.
    Both lines start the second row with the first call amount. Its mass grows geometrically with u
    ([`lin3h20_adm.call_mass`](proof/e595_to_e595_mass.v#L136)), so the input at every later visit is the actual call amount ([`lin3h52_chain.over_amountL`](proof/e415_to_e415_join.v#L112)).
  - Each child takes its first price at marker 1 of visit 4. This multiplies the mass by (4λ−3)λ³ before the change of scale.
    The ordinary stack and the line use the same recurrence with different starting masses. The ratio 16,336 is therefore constant
    ([`lin3w11_mass.mass_scale`](proof/lin3w11_mass.v#L12), [`lin3h32_rows.row_mass`](proof/h17_to_x17_mark.v#L160)).
    Use one coefficient B for every row, starting at i = 0. For a mass M at a window of width h the invariant is
    M + (λ−1)(87+30·4^k)B ≡ 0 modulo 4^(h+1). At the root take B equal to the weight divided by 15.
    The first row multiplies B by (4λ−3)λ² times the gain at the root ([`lin3ex6_wave.root_mass`](proof/ex6_to_ex6_wave.v#L235), [`lin3ex6_wave.carried_first`](proof/ex6_to_ex6_wave.v#L251)).
    Each further row multiplies B by (4λ−3)λ³ times the gain on its parent. The gain accounts for the change in λ−1
    ([`lin3ex6_wave.factor_mod`](proof/ex6_to_ex6_wave.v#L62), [`lin3ex6_wave.carried_chain`](proof/ex6_to_ex6_wave.v#L263)).
    Within a row the same multiplier advances B and M, and a pair of prices uses B₁+4B₂.
    Each check takes the mass at the current position, independently of the parent’s stopping date
    ([`lin3ex6_wave.carried_ok`](proof/ex6_to_ex6_wave.v#L180), [`lin3ex6_wave.carried_hit`](proof/ex6_to_ex6_wave.v#L187)). Put the factor 1 or 16,336 into the initial coefficient. The same induction then propagates either mass ([`lin3ex6_wave.carried_chain`](proof/ex6_to_ex6_wave.v#L263)).
  - The inward walk uses a fixed number of visits to row two. Put d = k−4 and B = 13·4^d−4.
    Substitution gives P0K(k) ≥ 150B+2k+601+36d, with equality at levels four and five.
    The difference is 38(4^d−1−3d)/3 ([`lin3e641_seed.budget_size`](proof/e311_to_e525_entry.v#L807)).
    From level five on, B ≥ 48. The budget covers root date 4B+15 for both openings,
    independently of the stopping date ([`lin3h52_chain.scheduled`](proof/e415_to_e415_join.v#L142)).
    At level five this is date 207 and the upper price estimate leaves just one bit.
  - Row two stops at or after the scheduled count and by the last root call.
    To bound its stopping date from above, use the price in ordinary units.
    A plain factor raised to the fourth power is at least 2^591. The corresponding
    bound for a marked factor is 2^599. At date u there are ⌊u/2⌋ marked factors,
    so the gain to the fourth power is at least 2^(595u − 4).
    The starting price contributes another 560 bits after cancelling the common
    scale and allowing for the full toll even on the line ([`lin3xw9_base.sufficient`](proof/exv_to_exv_dates.v#L19),
    [`lin3xw9_base.initial_price`](proof/exv_to_exv_dates.v#L36)). Thus the row stops by u whenever
    4·P0K(k) ≤ 595u + 2236. For either opening and k ≥ 5 the first unpaid
    turn C satisfies C ≥ 53·4^(k−4) − 4. Thus the last call m = ⌊(C−12)/4⌋
    satisfies m ≥ 53·4^(k−5) − 4. At level five both inequalities are equalities,
    with C = 208 and m = 49 ([`lin3v06_dates.root_growth`](proof/e623_to_w03_size.v#L507), [`lin3xw7_top.calendar`](proof/exv_to_exv_dates.v#L107)).
  - The same starting price also bounds the dates from below. Divide the starting
    price times 2^P0K(k) by the scale of row two. The result is between 2^(574+2k)
    and 2^(581+2k) ([`lin3e550_early.entry_band`](proof/e311_to_e525_entry.v#L743)). The upper estimate pays for
    every visit through date 9 even at level four ([`lin3e641_seed.budget_size`](proof/e311_to_e525_entry.v#L807)).
    For this direction, allow a factor 4λ for every visit. Starting the next row
    costs at most twelve such factors after dividing by the row scales. A further
    visit costs at most four more because 4λ′ ≤ (4λ)^4. A budget through 4t+12
    therefore covers t upstairs ([`lin3e641_cost.child_start`](proof/e270_to_e615_leaf.v#L1107), [`lin3e641_cost.price_transfer`](proof/e270_to_e615_leaf.v#L1131)).
  - A row with d rows left, counting itself, reaches 13·4^d − 3 by the tenth visit at the top
    ([`lin3xw3_top.start`](proof/e270_to_e615_leaf.v#L584)). This is also a lower bound on its stopping date. The first bounds
    are 49, 205 and 829. They suffice for all the marks left by earlier visits
    ([`lin3xw7_clock.dateOK`](proof/f57_to_xw7_clock.v#L142)). The same budget pays for every earlier visit, starting at
    level five ([`lin3e641_seed.covers_all`](proof/e311_to_e525_entry.v#L815), [`lin3e641_rate.budget`](proof/e445_to_i49_final.v#L113)).
  - For a row with d levels remaining put F = 4^d. Its stopping date u satisfies
    65F ≤ 5(u+3) ≤ 66F. The upper bound follows on row two from the price test
    and 3·P0K(k) + 11 = 23·4^k. Both bounds pass to the next deadline since
    ⌊(u−9)/4⌋ + 3 = ⌊(u+3)/4⌋ for u ≥ 9. For d = 1 and 0 the only possible
    dates are 49 and 10, on either stack ([`lin3xw7_top.dates`](proof/exv_to_exv_dates.v#L75)).

  - While a register reads, the proof keeps a margin for it ([`lin3e714_reserve.margin`](proof/e134_to_i06_rear.v#L152)). Its size depends on the register's kind, the scale X, its size q and a parameter r.
    The margin includes a multiple of X and a fraction of the width of the register's range. This width is 2·4^q without a head digit and 4·4^q with one ([`lin3e111_marg.zl`](proof/e111_conv_to_int.v#L37)).
    The fraction is the average of 1/r and 1/2^29 ([`lin3xs6_rel.dn`](proof/e134_to_i06_rear.v#L19), [`lin3xs6_rel.nu`](proof/e134_to_i06_rear.v#L20)). It stays at least 1/2^30, however many rows there are.
    Increasing r by one releases exactly 1/(2r(r+1)) of that width to pay for changing scale ([`lin3xs6_rel.margin_change`](proof/e134_to_i06_rear.v#L106)). The single steps of a reading,
    a marker, an end and a turn at a gap, are proved for every r >= 1 and every X >= 64 ([`lin3e714_step.marker_any`](proof/e134_to_i06_rear.v#L304), [`lin3e714_step.end_any`](proof/e134_to_i06_rear.v#L312), [`lin3e714_step.turn_any`](proof/e134_to_i06_rear.v#L322)); reading a train or a frozen word is put together from them.
    At a frozen word set d = zl − I, the signed distance from the register to its upper edge.
    If a new digit is needed it is 0 for d ≥ 0 and 1 otherwise. Before paying for the room used,
    four contacts reflect the register, giving 2d−4, 2d−28, (d+5)/2 and (d+13)/2.
    At the even K1 contact the head digits stay the same. The register value before subtracting the room cost is 4I+5.
    One calculation gives the remaining space and the low digits in all five cases
    ([`lin3e131_frzt1.contactValue`](proof/lin3e131_frzt1.v#L24), [`lin3e734_hold.frozen_any`](proof/e134_to_i06_rear.v#L369)).
  - To read one whole word there is one rule for both head digits ([`lin3x04_series.word_readX`](proof/e708_to_v21_tight.v#L235)). In two successive words the two corrections to the register's growth cancel.
    The register's walk over the whole words of a trail is one induction for both head digits ([`lin3x04_series.words_walk`](proof/e708_to_v21_tight.v#L294)); what stands behind the last whole word is read after it.
  - An odd root date and an even date of an ordinary row store the same kinds of fee.
    A full fee pays on its own. At date u, a fee shared by two words is the train cost of
    the prices at u−2 and u−1 ([`lin3xv7_root.slotPrice`](proof/e768_to_ya5_kstop.v#L446)). For these early prices
    one estimate gives the exact cost, its residue 1 modulo four and
    the bounds 4^P to 4^(2P+6) ([`lin3e722_place.train_band`](proof/e556_to_i44_tape.v#L568)).
    It follows from the same gap estimate as for a single placement
    ([`lin3e722_place.gain_band`](proof/e556_to_i44_tape.v#L555)). The token left after contact has leading
    term 1024X³·(22528X − 3840x − 960 + 3840b) after scaling by 15,
    where X = 4^P. The remaining terms are nonnegative. Thus
    60x + 15 ≤ 352X suffices to leave at least X cells
    ([`lin3e724_tok.token_poly`](proof/e556_to_i44_tape.v#L614)). Either form pays for the turn
    ([`lin3xv7_root.end_enough`](proof/e768_to_ya5_kstop.v#L458)).
    For the strip test at price y put A = 12P + 16 + 4y.
    For y ≤ AP and 352X < 15A, a single proof selects strip 0 or 1
    and proves the turn and the read of its resulting tape ([`lin3xy4_cell.low_visit`](proof/lin3xy4_cell.v#L145)).
    For AP < y ≤ 9X, [`lin3xz3_band.high_visit`](proof/lin3xz3_band.v#L47) does the same after landing one size lower.
    At 15A ≤ 512X the price selects a strip, and above that the whole train falls.
    On a strip the label L = KR(P) − 3y + 6 before the search obeys 4L + 3A = 128X + 24.
    Thus 352X < 15A < 512X puts L between 6X + 6 and 15X + 6.
    The search adds at most 3X. All later labels are bounded by the
    remaining register sizes. The weaker price bound y ≤ 9X suffices even
    for the fall beyond all strips ([`lin3xu9_mark.label_bounds`](proof/e702_to_xd9_head.v#L836)).
    Both entries leave the same suffix of markers. The upper one has
    a single marker already on the stack ([`lin3xu9_visit.finish_visit`](proof/f80_to_xv9_deep.v#L153)).
    Both readers use the same suffix and the same exit front.
    On the way to a frozen word, each dropped marker delays entry by one and shortens the remaining payment by one. Both sides can therefore read the word by subtracting their own cost from the same remainder ([`lin3ya5_walk.read_word`](proof/xv3_to_ya5_walk.v#L128)). The route also covers a waiting older word and the exceptional rung ([`lin3yb2_route.frozen_land`](proof/v20_to_ya5_stops.v#L360)).
  - At an unpaid visit above AP, the price exclusion gives a deficit D of at least 8L_f from the toll.
    At landing, size K must exceed f. The six-gap markers then have size at least 4^f,
    as does the inserted gap 3D+12. Requiring that much in the remainder G−4D−12
    both pays for the descent and lets either head read the resulting tape.
    One proof covers every position above AP with this much room, including both parities
    at the root ([`lin3xx4_read.lean_visit`](proof/xx3_to_yb1_mslot.v#L308)). The existing slot conditions bound G directly
    for a bare gap. A saved word alone uses the lower bound on the middle payment.
    When there is a separate fee, 100y ≥ 867X gives enough room in the six-gap marker.
    The same argument applies at the root and every higher row ([`lin3xx4_read.gap_fits`](proof/xx3_to_yb1_mslot.v#L280)).
  - At a slot where the two frozen words share a fee, both readers must avoid narrow intervals.
    The reader entering behind KE starts at rung 2P+2. The one behind K1 starts one rung lower.
    On rung n both need 8Lₙ−6P−4, so a single test on the remainder of the fee suffices
    ([`lin3xy4_cell.clearFee`](proof/lin3xy4_cell.v#L40)). Write b, c, y for the prices at dates u−2, u−1, u.
    Set X = 4^P and A = 12P + 16 + 4y. For 24X < A and 15A ≤ 472X, the train cost
    minus four and the cost of the short visit is exactly
    1024X² − 128X(y−b) − 32X + b + 4c + 9P + 14 ([`lin3xy4_rest.rest_form`](proof/xy4_to_xz6_num.v#L260)).
    The same elapsed time bound gives the required low digits at all three dates
    ([`lin3zg_free.free_at`](proof/xy2_to_xz1_pass.v#L425)).
    One spacing argument excludes the intervals here and the narrow window above 15A = 512X.
    Their centers have the form C = 5·4^m or 8·4^m. For a power of two D, either D divides 4C
    or C ≤ 3D/4. A nonzero multiple of D at distance strictly less than D/4 from C must therefore equal C
    ([`lin3xz3_num.power_hit`](proof/xy4_to_xz6_num.v#L35)). At the fee the multiple lies strictly below C, and above 512X
    the residues modulo three differ.
    In that last case both the raised price and the length of the train contain 160·4^q,
    where q is the size of the remaining train. Cancelling it proves that the amount left
    covers 4^f, the floor used for reading. The same bounds justify the walk and the read
    ([`lin3xx3_deep.deep_numbers`](proof/xx3_to_yb1_mslot.v#L37)).
  - If the ordinary mass stays below threshold, neither stack stops on price.
    Combining this lower bound with the deadline argument gives the dates for
    both stacks ([`lin3xw7_top.dates`](proof/exv_to_exv_dates.v#L75), [`lin3xw7_top.calendar`](proof/exv_to_exv_dates.v#L107)).
    The bound extends to the contact row, where it gives 10. On the first line the two
    rows reach dates 49 and 10, so it suffices to pay through 48 and 9
    ([`lin3e623_top.budgets`](proof/e573_to_e601_four.v#L281), [`lin3c5_root.price5`](proof/c5_root_to_root.v#L52)).
  - Both starting positions use one comparison of the mass at marker zero with the root limit.
    Scaling by 1 for the ordinary start and 16,336 for the line brings the prices into the same
    units ([`lin3w23_marker.root_cap`](proof/e726_to_xu2_inst.v#L139), [`lin3w23_marker.marker_mass`](proof/e726_to_xu2_inst.v#L154)). The charge just before the last turn gives a bound
    of 30 times the limit, enough to keep the marker at or below AP on the last turn
    ([`lin3xw5_facts.kept_before`](proof/x32_to_yb1_grow5.v#L36)). When the fourth pair merges in full on the line,
    a bound of 256 times the limit controls marker zero’s excess over the toll on the next turn
    ([`lin3xw5_facts.fee_next`](proof/x32_to_yb1_grow5.v#L48)). At level four, marker 12 on turn 49 has mass at most 41 times
    the limit, leaving at least a quarter of the root power before the toll ([`lin3zl4_row.value12`](proof/lin3zl4_row.v#L63)). The same calculation gives all three bounds ([`lin3w13_rootg.root_bounds`](proof/e726_to_xu2_inst.v#L71)).
  - The row index determines its width, multiplier and offset. On the inward walk,
    u visits to a child require 4u+9 visits to its parent. Counting back from ten at the top,
    the schedule gives 13·4^a − 3 visits to a row with a rows above it, counting the contact row
    ([`lin3xw3_top.start_S`](proof/e270_to_e615_leaf.v#L590), [`lin3h53_stack.layersAt`](proof/e415_to_e415_join.v#L225)).
    The first funded call supplies the mass of row two ([`lin3e648_mark.inward`](proof/e573_to_e601_four.v#L94), [`lin3e623_top.row_paid`](proof/e573_to_e601_four.v#L274)).
    The first two blocks determine the next row’s opening amount
    ([`lin3h42_mass.clock_mass`](proof/h42_to_xg2_three.v#L17)). This gives the same inward induction for both paths.
    The price test then pays for each visit before the actual stop ([`lin3xz1_state.at_stop`](proof/xy2_to_xz1_pass.v#L504)).
  - One step in a child row takes four steps in its parent. The first three are ordinary steps. The fourth carries the child's result up one row.
    A prepared row fixes the amount sent to the child and the slot that takes its result
    ([`lin3e558_action.carries`](proof/e558_to_e583_call.v#L17)). The same slot handles a visit, an exit or a walk.
    An ordinary ascent is a carry that leaves the suffix unchanged.
    Both use the same walk through the callers ([`lin3e673_carry.parent_up`](proof/e558_to_e583_call.v#L69)).
    Once the parent can execute a visit and handle each payment,
    the child can do the same ([`lin3e636_base.parent_service`](proof/e235_to_x75_room.v#L460)).
    The root supplies this argument at the first call
    ([`lin3h52_chain.root_service`](proof/e415_to_e415_join.v#L207), [`lin3e623_top.from_root`](proof/e573_to_e601_four.v#L357)).
  - Every row runs to its deadline. If the stopping date is earlier than the
    deadline, the machine takes at least one step. At level k ≥ 5, the first row above the root stops by the
    root’s last call m and its deadline is m+1. This supplies the strict
    inequality in [`lin3xz1_pass.through_root`](proof/xy2_to_xz1_pass.v#L906) ([`lin3xw7_top.calendar`](proof/exv_to_exv_dates.v#L107)). The caller may request one more visit on the same upper tape
    ([`lin3xz1_state.resume`](proof/xy2_to_xz1_pass.v#L573), [`lin3xz1_pass.stack`](proof/xy2_to_xz1_pass.v#L847)).
  - Both starts read the amount at visit q from the same indices as the free row ([`lin3h15_e504_hist.due`](proof/e495_to_e498_short.v#L20), [`lin3h05_origin.atDateO`](proof/e494_to_h10_route.v#L81)).
    The root compares its mass at marker ⌊(q+1)/2⌋ directly with its ceiling
    ([`lin3h17_e546_gate.limit_iff`](proof/e495_to_e498_short.v#L650)). Each visit multiplies the mass by at least λ₂.
    Since λ₂ exceeds 16,336, one visit more than pays for the difference between the two starts.
    To find the root date on the line, test the line’s price once at the ordinary root date C.
    The answer is C if the price exceeds the ceiling and C+1 otherwise
    ([`lin3h68_root.cost_window`](proof/e445_to_i49_final.v#L533), [`lin3h68_root.root_dateL`](proof/e445_to_i49_final.v#L545)).
    From level five on, the price bound at q leaves tape space through q+1 for either start.
    The price grows by nearly 37 bits per visit while the space test needs 36
    ([`lin3h52_chain.paid_room`](proof/e415_to_e415_join.v#L130), [`lin3e676_root.root_walk`](proof/e556_to_i44_tape.v#L928)).
    For a regular start at level k ≥ 6, if the root price is still within its ceiling at q, then 36(q+11)+2k+206 ≤ pK ([`lin3e548_count.ceiling_bound`](proof/e407_to_e490_ten.v#L331)).
    On the last turn T the charge has reached 2^pK. The turn bound gives pK ≤ 36T+2k+206 ([`lin3e699_bound.turn_bits`](proof/e445_to_i49_final.v#L237)).
    Taking q one before the root date C gives C+10 ≤ T ([`lin3e699_bound.root_margin10`](proof/e445_to_i49_final.v#L269)).
  - At the same turn the regular charge is 16,336 times the charge on the line. Each turn multiplies both by 68,317,413,376.
    At every level, test the line at T. If the charge is still affordable, it stops at T+1. Otherwise it stops at T ([`lin3i38_budget.turn_cutL`](proof/i38_to_x03_budget.v#L34), [`lin3i38_budget.turn_window`](proof/i38_to_x03_budget.v#L58)).
    Passing the turn before T gives 35(T+1)+2k+129 < pK ([`lin3e700_space.last_limit`](proof/e445_to_i49_final.v#L327)).
    This one bound leaves four more turns after any exit from the crossing on both starts ([`lin3e700_space.turn_limits`](proof/e445_to_i49_final.v#L335), [`lin3e700_space.space_turnsO`](proof/e445_to_i49_final.v#L347)).
  - At visit Q the last retained marker m satisfies 2m ≤ Q+1. Therefore every retained marker j has j ≤ d+1 at its own date d = Q−j. This one inequality puts all the writes and the possible merge in the range of the same price test ([`lin3x03_u_e546_all.all_dates`](proof/e495_to_e498_short.v#L609)). The root follows the price formula from date zero ([`lin3h15_e504_hist.written_price`](proof/e495_to_e498_short.v#L44)). One comparison in the visit and marker indices serves the root and every other row ([`lin3e555_order.gain_order`](proof/e495_to_e498_short.v#L512)).
  - Across a row, one step toward a higher marker index multiplies its price by at most four. On the next visit each old price increases by a factor of at least sixteen.
    Thus when a marker exceeds AP, the first such index moves left by at least two on the next visit, stopping at zero ([`lin3e652_bound.advance_money`](proof/e318_to_i23_rows.v#L524), [`lin3e663_drift.next_bar`](proof/e318_to_i23_rows.v#L559)).
    The boundary stays inside the prefix whose residues have already been checked. The same argument works if the check was made a visit earlier ([`lin3e716_iter.keep_later`](proof/e556_to_i44_tape.v#L150)).
    These scans use a stronger lower bound on growth, λ ≥ 50 ([`lin3e669_origin.turn_rate`](proof/e445_to_i49_final.v#L176)). At that rate, crossing the ceiling guarantees the toll at the same marker one visit later ([`lin3e766_growth.next_toll`](proof/e556_to_i44_tape.v#L227)). Neither the scan nor the slot reader needs the row index.
    The return uses one bound at the last visit. The price at marker zero is at most the toll plus 64·4^P ([`lin3f27_link.feeBound`](proof/e556_to_i44_tape.v#L374)). If a marker survives, its ceiling already gives this bound. Otherwise it bounds the actual fee. This same inequality forces at least two surviving markers one turn earlier ([`lin3xf5_mark.previous_two`](proof/exv_to_zg_exit.v#L28)). The ordinary rows and both roots therefore use one proof of all turns through the last ([`lin3xf5_scan.through`](proof/exv_to_zg_exit.v#L157)).
  - Let C be the root date for either start and j = ⌊(C+1)/2⌋. At every date q ≥ C, all markers through ⌊(q+1)/2⌋ have the required residue ([`lin3h70_root.root_digit`](proof/e445_to_i49_final.v#L737)).
    If the root goes first, retain j markers at C. Otherwise the price of marker j has passed the ceiling, so at C+1 that same marker pays the toll.
    Any count from j through C+1 then allows the row to keep turning ([`lin3e716_seed.root_retain`](proof/e450_to_xw2_fold.v#L147)).
  - Reading the root row ([`lin3e786_fields.landed_fields`](proof/e450_to_xw2_fold.v#L120)) and making its last visit ([`lin3e787_shift.visit_now`](proof/e450_to_xw2_fold.v#L262)) are independent of what stands below it. At level 4 the root date is already the last turn. From level 6 on, [`lin3e787_shift.visits_to_shift`](proof/e450_to_xw2_fold.v#L276) takes an ordinary saved root to that last turn.
  - At C the root tests marker ⌊C/2⌋. It keeps its slot if the price reaches the toll, or if C is odd and the price exceeds AP ([`lin3h68_root.rootFirstL`](proof/e445_to_i49_final.v#L499)). Otherwise the payment at C−1 guarantees room for one more placement. After that placement the root keeps the new slot at C+1 ([`lin3ya7_roots.hold_slot`](proof/x32_to_yb1_grow5.v#L212), [`lin3ya7_roots.place_slot`](proof/x32_to_yb1_grow5.v#L241)).
    Both choices give the same information about the actual tape, the number of markers, the prices and the return over the root. An ordinary level takes the saved row to its stopping place and a line takes it to refusal ([`lin3xt2_site.kept_site`](proof/e768_to_ya5_kstop.v#L395), [`lin3ya7_roots.line_law`](proof/x32_to_yb1_grow5.v#L268)).
    Both head digits use the same rule to rewind a saved row ([`lin3f80_f26_generic.row_rewind`](proof/lin3f80_f26_generic.v#L119)). The two readings are [`lin3v13_scan.rewind_read`](proof/c5_to_xv5_slot.v#L192) for head 1 and [`lin3zg_exit.sweep_walk`](proof/exv_to_zg_exit.v#L228) for head 0.
  - A trail starts in one of two ways, regular or irregular, and the laws on its free row take that as a parameter: one step of the row by a walk through its labels, and the shift of the row by one place
    ([`lin3e525_relay.walk_shift`](proof/e311_to_e525_entry.v#L94), [`lin3e610_shift.shift_roomO`](proof/e311_to_e525_entry.v#L41)). When the head is refused a turn in front of a pair, one theorem gives the finished trail for both starts and any number of turns behind it ([`lin3x75_tail.tail_slot`](proof/lin3x75_tail.v#L16)).
  - An unpaid row reaches its date before its deadline with its price below the toll. Common facts about earlier visits
    ([`lin3zg_free.freeRow`](proof/xy2_to_xz1_pass.v#L290)) follow from the date bound on both stacks ([`lin3xy2_rows.free`](proof/xy2_to_xz1_pass.v#L667)).
    The same theorem then gives a readable slot or a carry ([`lin3zg_free.free_slot`](proof/xy2_to_xz1_pass.v#L410)).
    A carry gives a visit to the row above and leaves a bare gap ([`lin3xy4_gate.send_visit`](proof/xy2_to_xz1_pass.v#L457)).
    Both the ordinary visit and the possible extra visit
    can be proved with the rows behind the slot left as a variable ([`lin3xz1_state.placement`](proof/xy2_to_xz1_pass.v#L560), [`lin3xz1_state.resume`](proof/xy2_to_xz1_pass.v#L573)).

  - For a returning register with head digit 1, the walk back over the root and then the rows above it has one proof for one row (level 5), two rows (level 6) and longer stacks ([`lin3xv4_link.sweep`](proof/f80_to_xv9_deep.v#L356)).
    Each row preserves the lower bound on the height of the returning register. The whole walk can lose at most one cell at the root, independently of the number of rows ([`lin3xv4_link.stackRead`](proof/f80_to_xv9_deep.v#L346)).
    On a line of root price P and contact price T, the sweep adds at most g cells, where g + 2(P+3) + 10(T+4) ≤ L(P+4) at exit date L. Charging the upper row against the root visits leaves three passes of width P+3. Even with an extra pass at the root, two remain ([`lin3v06_grow.charged`](proof/e556_to_i44_tape.v#L1179), [`lin3yb1_stepM.sweep_stack`](proof/xy1_to_yb7_step.v#L35)).
    Read the register and the saved gaps at the last date on both paths
    ([`lin3ya7_exit.exit_at`](proof/h95_to_xx3_read.v#L155)). On the immediate path, the two turns from the first pair
    to the third give the short width or one more cell. This also works on level five
    ([`lin3ya7_exit.immediate`](proof/h95_to_xx3_read.v#L177)). The delayed path uses the same rule after the next root
    visit ([`lin3ya7_exit.delayed`](proof/h95_to_xx3_read.v#L197)). The two reference widths differ by the upper width
    plus two ([`lin3yb1_own.short_offset`](proof/x32_to_yb1_grow5.v#L162)).
    The two origins differ by at most one pair and one turn. Each root visit costs four ordinary turns less one cell. Counting those turns together gives a single bound for the ending width and the available space on either route ([`lin3w11_size.visitsO`](proof/ex4_to_xp0_read.v#L176), [`lin3w11_size.window`](proof/ex4_to_xp0_read.v#L230)). Write T for the contact size and P for the width at the root.
    At the turn, the height H satisfies 2T + P + 4 ≤ H ≤ 3T. The four ordinary
    turns in a root visit give P+4 cells. This lets every later row use the
    same lower bound, regardless of where the child stopped
    ([`lin3w11_size.cost`](proof/ex4_to_xp0_read.v#L213), [`lin3v19_hbot.baseH`](proof/e768_to_ya5_kstop.v#L37)).
  - When the price at the root date is above AP (about 8·4^P) and below the toll, the same argument works on all four kinds of level ([`lin3yc1_miss.miss_form`](proof/xv5_to_yb1_mroot.v#L185)).
    It describes the visit to the next date, the bottom left behind and how the returning register reads it ([`lin3yc1_form.rootForm`](proof/e768_to_ya5_kstop.v#L1216)).
    The starting mass, head digit and margin are parameters.
    An empty root fits the same argument by allowing one extra marker on return ([`lin3ya6_miss9.empty_form`](proof/xv5_to_yb1_mroot.v#L465)).
    If the visit calls the second row, its walk supplies the extra step in the same placement argument ([`lin3yc1_form.rootTurn`](proof/e768_to_ya5_kstop.v#L1210)).
- **Up to the opening of level 4** ([`lin3z10_open4.blank_open4`](proof/lin3z10_open4.v#L12)). The two computed stretches share one evaluator, [`lin3zh_small`](proof/lin3zh_small.v). Between them, [`lin3e79_x3.start_x3`](proof/e25_to_e79_x3.v#L146) takes the level-three start to the exact input of the second script. Each script gives its moves names and repeat counts.
  A pass tries two jumps and then a walk. The two scripts share this sequence.
  The far end of the tape starts with seven ones, then repeats the same pair of runs
  3,829 times before a short tail ([`lin3e25_far2.Xfar`](proof/e25_to_e79_x3.v#L15)). The input for the next descent
  is built directly from runs ([`lin3e79_x3.x3`](proof/e25_to_e79_x3.v#L145)). Near the low end of the resulting number,
  twelve bits repeat 4,308 times ([`lin3e52_e2.e2_s`](proof/e52_to_e52_e2.v#L71)).
  Each move comes with a proof that it follows the machine rules. When a move cannot apply, the tape and state are unchanged. For example, placement uses a single rule whether the train is stored compactly or written out on the tape ([`lin3z09_eng.placeMoveY_sound`](proof/c4_to_z09_eng.v#L608)).
  The evaluator reads a register's counter, digits and ending together with the remaining tape on each side ([`lin3s10_lm.readV`](proof/b2_to_d1_level2.v#L283)). A successful read describes the register for any two continuations ([`lin3s10_lm.mklmv_den`](proof/b2_to_d1_level2.v#L285)).
  On either side of a finite description, the rest of the tape is either blank or still unknown. A step can draw extra zeros only from a blank continuation ([`lin3b2_rle.macroAt_sound`](proof/b2_to_s3_walk.v#L201)). The same principle fixes how much room a gap supplies ([`lin3b2_sim.take_gap_spec`](proof/lin3b2_sim.v#L55)). One jump and round theorem ([`lin3s10_lm.advance_sound`](proof/b2_to_d1_level2.v#L367)) therefore works for a bounded local calculation, a packed train and a tape written out to the end. The sweep keeps the same two choices at its right edge ([`lin3e47_frame.e_sw_sound`](proof/e47_to_s17_sim.v#L361)).
  To read a register at position ρ, save enough low digits of 3ρ+1 to pay for the correction to the high word. Each high letter costs at most four. With that reserve, the remaining digits give the ordinary letters directly ([`lin3z09_word.high_block`](proof/lin3z09_word.v#L111)). The same reader extracts a window of digits ([`lin3z09_word.lowDigits_eq`](proof/lin3z09_word.v#L99)). If a long run of zeros leaves the low index close to either endpoint, count from that end. Its distance grows by at most one per letter ([`lin3z09_word.endWord_eq`](proof/lin3z09_word.v#L142)).
  A descent from p+1 to h checks the blank gap once ([`lin3z09_fd.descend`](proof/c4_to_z09_eng.v#L245)). The first step uses [`lin3e9_unit.bOf`](proof/e9_to_e16_pi.v#L681) cells and leaves a fresh register. From then on, each step uses the difference between consecutive values of [`lin3e108_end.UKg`](proof/e108_to_xv8_fall.v#L15). The intermediate terms cancel, so the rest costs exactly UKg(p) − UKg(h) cells.
  For a regular gap G, G+2 is a power of two. Divide the word value T = 3ρ − D by G+2, rounding down. If the quotient is positive, the parity of its trailing zero count determines the borrow correction ([`lin3s8_bor.loan`](proof/c1_to_s8_bor.v#L507)). Each intervening zero digit in base four contributes two zero bits. The same rule handles one block and proves the arithmetic used to cross a whole train ([`lin3r14_win.fsRun_regW`](proof/c4_to_r14_win.v#L142)).
  For an ordinary word the correction D is three times the length plus the number of base-four digits 2 minus the number of digits 1. This last difference is the alternating sum of bits, starting with a minus sign at the low bit ([`lin3e21_reg.word_excess`](proof/e21_to_e196_balance.v#L42)). The train and the pass use the same low-digit reader to compute D.
  When crossing a packed train, the `t1` calculation treats the register as one round ahead of its logical position. The contact writes that round's two final digits and uses four zeros from the following gap ([`lin3s8_chain.marked_round`](proof/lin3s8_chain.v#L65)). Accounting for these four zeros gives one block rule for both endings and for both register parities ([`lin3s8_chain.train_block`](proof/lin3s8_chain.v#L147)).
  If U is the value after subtracting the gap contribution at height q, then 15U − 2·4^(q+1) quadruples at the next block ([`lin3r14_win.Uz_balance`](proof/c4_to_r14_win.v#L90)). The last twelve base-four digits suffice to certify the accelerated jumps. A bound on D protects the remaining digits ([`lin3s7_child.fits_ok`](proof/c1_to_s8_bor.v#L33)). From block index 13 onward the window no longer depends on the initial word ([`lin3r14_win.Uz_far`](proof/c4_to_r14_win.v#L194)). The only possible nonzero residues then occur at heights 1 to 11. Coq checks these cases once ([`lin3r14_win.far_fits`](proof/c4_to_r14_win.v#L217)).
  A sweep moves a zero, a one, a pair or a merged digit onto its stack. Prove once that a property preserved by those four moves holds when the sweep ends or turns ([`lin3t_round.sweepE_preserves`](proof/r_to_t_count.v#L258)). The same induction now gives the execution, arithmetic, size and bottom of the stack. An ordinary round starts with a 3 on the stack. The child sweep uses the same continuation with an empty stack ([`lin3t_round.rest`](proof/r_to_t_count.v#L215)).
  The child proof needs three measurements of a word. Its action on an input with slope zero gives the number of cells minus three times the digit count. At slope one, the first output gains the position, and the second is (−2) raised to the number of digits ([`lin3e16_child.qf_observations`](proof/lin3e16_child.v#L10)). These two evaluations recover all three measurements. A successful partial sweep ends the general sweep on the same stack ([`lin3s_frame.psweep_end`](proof/s_frame_to_shed.v#L18)). This also proves that each stack entry is at least two.
  The child calculation reads two exposed gaps. It counts the gaps still to cross, including the last gap of six zeros. The same proof covers one step and a whole train ending at that gap ([`lin3z09_child.chainGY_sound`](proof/c4_to_z09_eng.v#L450)). It applies [`lin3e16_child.childChk_run`](proof/lin3e16_child.v#L263) directly with the untouched tape on either side ([`lin3z09_child.childY_sound`](proof/c4_to_z09_eng.v#L536)).
  At a join, the first digit 2 is followed by a word of zeros and ones and a suffix of seven or nine digits. Each return leaves that word unchanged and adds three to the counter. This leaves a short tape to run in full ([`lin3r3_junc.win_rounds`](proof/r3_junc_to_junc.v#L136)). The three possible contacts at either suffix select how many returns to run ([`lin3r3_macro.jtab`](proof/m3_to_s6_dd.v#L67)).
  In state B a sweep crosses 0111 in six steps and each further triple of ones in three. This makes 0111111 a nine-step block that writes a 2 and a 3 on the left. When only one zero separates two blocks, the head is ready for the next one. The proof follows the changing runs on both sides directly ([`lin3s4_sweep3.sweepRuns_ok`](proof/d27_to_s14_ffast.v#L152)).
  Every script therefore ends in a reachable state ([`lin3zh_small.runS_ok`](proof/lin3zh_small.v#L114)). Coq checks that these scripts reach the exact opening of level 4. After this point no part of the run is evaluated.
  During a walk, keep the first two zeros on the right of the head. Popping a stack entry t inserts t−2 zeros and three ones immediately after them ([`lin3s3_ret.walk_return`](proof/b2_to_d1_level2.v#L463)). This gives one return rule for a short walk, a packed stack and a walk written symbolically. Two entries of sizes 2 and 3+m therefore make a gap of m+1 zeros and a block of six ones ([`lin3d26_walk.returned_dstk`](proof/d18_to_d26_hand.v#L197)). Even the last entry of the stack uses this rule. The head then turns at the left edge using 220 of the zeros there ([`lin3d38_level0.leftend_ret_frame`](proof/lin3d38_level0.v#L19)).
  In a register scan the first coordinate of the stack value has the parity of the last input digit. After a nonempty scan ends, the top entry is a bit. Thus every even final digit leaves a zero there ([`lin3e90_pair.preP_core`](proof/e54_to_e90_res.v#L370)).
  A register round either reads four zeros or clears a frozen symbol. A round that reads can leave at most one more frozen symbol. With m reads still to make and f frozen symbols, 2m+f decreases in either case. This locates a stopping place after the requested reads and any pending free rounds ([`lin3e93_hd0.seek_reads`](proof/e54_to_e90_res.v#L815)). The head digit supplies room for one carry ([`lin3e88_law.runs_word`](proof/e54_to_e90_res.v#L118)).
  On an ordinary register with empty tail, let I be the word value minus the gap.
  A marker followed by h zeros changes I to 4I + 4 − h. The ending Db has two
  markers separated by one zero, with a final one left over. The two changes
  give 16I + 16. One induction reads both the train and its ending
  ([`lin3e98_train.db_train`](proof/e51_to_z07_low.v#L62)). When a frozen register wakes, the next marker
  can read the word directly. Count the cells once from the start of the wake
  through the marker ([`lin3e106_cons.after_marker`](proof/e98_to_e106_ev.v#L152)).
  A fresh word and an upper contact start the same collision. Subtract
  the gap from the value of a word of length q to obtain V. For positive V,
  the last two bits of the gap determine a carry and the final pair.
  The stack stores a word of length q+1 and value 4V+4
  ([`lin3e204_digits.save`](proof/e137_to_e293_walk.v#L260), [`lin3e196_born.collision`](proof/e137_to_e293_walk.v#L324)).
  A train and a marker both expose four zeros followed by a gap.
  This gives one opening for the initial and later pairs ([`lin3e196_born.open_pair`](proof/e137_to_e293_walk.v#L402)).
  For a later pair, write P = P0K(k). Six cells precede the overflow.
  The remaining costs are strength + 3P + 7 and c + 8·Lp(P) − 3P − 3.
  The two terms in 3P cancel. The opening sweep spends exactly c = 4.
  Thus the pair costs strength + 14 + 8·Lp(P)
  ([`lin3e36_deb.debc_K`](proof/lin3e36_deb.v#L40), [`lin3e205_pair.pair_price`](proof/e137_to_e293_walk.v#L832)).
  The odd head at Dv already carries the required reading and gap.
  Both arrivals can run the second train directly from that head and
  use the same return ([`lin3e218_return.return_pair`](proof/e121_to_e202_path.v#L227)). For a train
  of length p with input value I at height q, the crossing bound
  4^q + 2·4^p ≤ 3I gives 4^(p+q) ≤ 3·trv(p,I). After Dv and the
  second train, at least 4·4^z remains. This covers the final fee
  and leaves a counter of at least 3·4^z.
  On the return to the parent the two leading cells leave exactly 6·Lp(p)
  zeros before the train. This is also the gap in the return from a child.
  Adding to a gap increases the mass and decreases the reading by the
  same amount. On an even block the reading differs from its potential
  by −4q−8, independently of the index. At a merge the block index ρ
  therefore determines the debt and
  the counter. With a shortfall the next train reads the current block
  directly ([`lin3e213_contact.scene_holds`](proof/e210_to_e690_price.v#L102)). With enough to pay for overflow,
  the overflow calculation starts at ρ and leaves exactly the counter
  predicted by the gain ([`lin3e220_choice.overflow_merge`](proof/e210_to_e690_price.v#L408)).
  With an empty head, the register KE freezes directly into the word WOv.
  The gap left is g + base(q) − I − cOv(q) ([`lin3e213_contact.empty_return`](proof/e210_to_e690_price.v#L70)).
  A blank tail can supply precisely the gap that step requires.
  The first packet freezes by the usual rule for an empty head. At width
  q = PbK(ka) the last word contributes q cells. The first charge is
  strength(ka,i) + 3·P0K(ka) + 7 ([`lin3e196_born.spill`](proof/e137_to_e293_walk.v#L371)).
  The same 16q+24 blanks suffice to read the marker before either descent
  ([`lin3e136_ev.plain_marker`](proof/e136_to_e608_balance.v#L372)). The remaining word needs just its block
  index, width and price ([`lin3e136_gap.canon_gap`](proof/e136_to_e608_balance.v#L66)).
  The first four blocks start an ordinary cycle at i = 4 and j = 1.
  The first climb uses the usual digit test. With m = i − 2j = 2,
  keep m in the exact factor and use max(5,m) only to bound the width.
  This gives the signed reserve and positive quarter-width needed for
  the next contact ([`lin3e492_up.tested_ascent`](proof/e488_to_e607_rise.v#L59)).
  The width q = PK(k) is a multiple of four and the first remainder is
  one modulo four, so the head shifts by exactly six. Put x = 4^q
  and write r, s, t for the remainders at (i+2,j+1), (i+4,j+1), (i+6,j+2).
  The return and the bill share their quadratic and mixed terms.
  Subtracting gives Y = 128x(t−r)+32x−15q−r−26−4s for every child test.
  The same formula gives 100x ≤ Y and the three upper bounds
  ([`lin3e703_bound.test_limits`](proof/e33_to_e509_amount.v#L266)). The two earlier prices differ by a
  factor of 256, giving the coefficient 1+4·256 = 1025. For 2w ≤ P0K(k),
  15Y ≡ 1600·4^k+275+1025·Yq(k,i+2,j+1) modulo 4^w
  ([`lin3e703_bound.cycle_digits`](proof/e33_to_e509_amount.v#L247)). The last term disappears at full width.
  During descent, the reading and cell count of the old word sum to
  4^(p+1) − 2p − 10. The cell count therefore cancels from the charge.
  The width left is 4p + 17 + trainMass(p−1) + (4^(p+1) − afterI p G).
  Both K1 exits use this calculation ([`lin3e197_dash.span`](proof/e137_to_e293_walk.v#L479), [`lin3e197_span.paid_descent`](proof/e137_to_e293_walk.v#L550)).
  Across all three registers, a train using b blanks changes the reading
  from V to V−b and the counter from B to B+b. At closure b cancels
  from both the counter and the gap. The same charge
  V + 4^(q+1) + 8·Lp(q−1) + 8 works for all three. For q ≥ 2 and
  0 ≤ V ≤ 4^(q+1), it is at most 16·4^q
  ([`lin3e136_ev.close_after`](proof/e136_to_e608_balance.v#L347), [`lin3e203_ret.price_bound`](proof/e136_to_e608_balance.v#L238)).
  Both routes restore the same word with G − Uout(p) − Kd(p) cells to spare
  ([`lin3e205_fall.child_train`](proof/e137_to_e293_walk.v#L719), [`lin3e204_normal.resume_word`](proof/e137_to_e293_walk.v#L735)).
  The first amount is exact at every index i. With p = P0K(k), F = 4^(p+2),
  gap G = GK(k,i), and gap increment d = dK(k), its numerator is
  fee15(i) + 10F + 285G + 15d + 90p + 515. The register correction
  cancels before division by 15. The division is exact because F ≡ 1
  modulo 3 and F² ≡ 1 modulo 15 ([`lin3e83_law.tok15`](proof/e83_to_e105_model.v#L25), [`lin3e89_tokj.tok1_15`](proof/e89_to_e493_accept.v#L43)).
  Two indices later the gap is 256G + 17d. Substitution gives the same
  second token from either starting rule ([`lin3e89_tokj.tok2_alg`](proof/e89_to_e493_accept.v#L56)).
  Let r(i,j) be the landing gap and T(i,j) the token. At each next
  marker r(i+2,j+1) = T(i,j) − 6 + 4r(i+2,j) − KR. This recurrence
  determines every gap after the first landing. Induct on the number of
  tokens, letting an arbitrary word cover the first gap. Appending token
  x to that word exposes x−2 zeros and six ones before the same suffix
  ([`lin3e486_front.push_gap`](proof/e210_to_e690_price.v#L522)). The shorter walk gives the previous landing.
  The recurrence pays for the next one
  ([`lin3e494_follow.next_gap`](proof/e210_to_e690_price.v#L550), [`lin3e494_follow.follow_blocks`](proof/e210_to_e690_price.v#L564)).
  Since T(i+2,j+1) = 4T(i+2,j) − 3T(i,j) decreases strictly with j,
  T(i,j) > T(i+2,j) > T(i+2,j+1). A lower bound on the outgoing
  token therefore covers the incoming token as well. At a stop it is
  enough to check the token bound at the last token ([`lin3e368_origin.slot`](proof/e227_to_e373_lift.v#L142)).
  For gap g, the tape shows a one followed by g+2 zeros and a suffix.
  After a return g = m+3. After a placement g = 6·Lp(P) and the train
  begins the suffix.
  The same argument reads both tapes ([`lin3h94_placed.slot_trailO`](proof/e20_to_xh4_ser.v#L125)).
  Whether the incoming gap G comes from a returned walk or a new token,
  placing the next token T leaves w satisfying 3w = 3G + 20 − 4T
  ([`lin3e221_place.place_reading`](proof/e121_to_e202_path.v#L329)). The price bounds keep both remainders
  nonnegative whenever the exponent is nonnegative. The next gap formula
  holds even on the first cycle, whether or not the next crossing is enabled
  ([`lin3e221_blocks.rem_nonneg`](proof/e210_to_e690_price.v#L446), [`lin3e222_pair.cycle_exact_at`](proof/e221_to_e308_gate.v#L104)).
  For a regular width n put X = 4ⁿ. The two constants in the merge bill
  have a common leading term L = 4096X² + 5760nX. After multiplying by 15,
  the even constant is L + 7680X − 120n − 436 and the odd constant is
  L + 7840X + 45n + 154 ([`lin3e38_lvk.PE_exact`](proof/e37_to_e127_toti.v#L159), [`lin3e38_lvk.OG_exact`](proof/e37_to_e127_toti.v#L173)).
  At n = PK(k) this gives 4096X² ≤ 15g, g ≤ 2048X² and g ≡ 3 mod 4 for
  the gap g before pair four. The prices of the two intermediate remainders
  give g as an affine function of the amount at the start of the turn
  ([`lin3f14_gap.cycle_band`](proof/lin3f14_gap.v#L36), [`lin3xx5_rest.produced_form`](proof/lin3xx5_rest.v#L31)).
  The same list of blocks works on both sides of the first date. The origin
  correction cancels from the remaining suffix length, so both descriptions
  give the same left tape at every date ([`lin3e525_bridge.same_leftO`](proof/e488_to_e607_rise.v#L108),
  [`lin3e526_path.freeLeftO`](proof/e488_to_e607_rise.v#L123)).
  An ascent joins two consecutive carries. The first sets the gap and the
  second supplies the register. The incoming remainder determines both
  the saved token and the register charge. This gives one balance law
  before the first date, on later turns and at a full fourth merge
  ([`lin3e224_rear.data_at`](proof/e221_to_e308_gate.v#L376), [`lin3e224_rear.balance_at`](proof/e221_to_e308_gate.v#L394)).
  In all three cases the first token must pay for the next placement.
  At both ordinary carries and full fourth merges the final remainder
  gives the same price ceiling and fixes the low digit of the returned
  gap. The ordinary bound on that remainder also gives a lower bound
  on the gap ([`lin3f16_price.child_price`](proof/e450_to_xw2_fold.v#L373), [`lin3f16_price.carried_token`](proof/e450_to_xw2_fold.v#L401)).
  For the table estimates the resulting charge is exact too, with
  320h = H0 ([`lin3e105_model.token_exact`](proof/e83_to_e105_model.v#L114), [`lin3e109_num.prices`](proof/lin3e109_num.v#L32)).
  Both openings run the same train after reading the next pair.
  Taking d cells from the gap decreases the reading by d and increases
  the mass by d ([`lin3e359_cross.opening_train`](proof/e197_to_e356_size.v#L555)). An ordinary opening
  spends the entire gap here. A line spends only the marker price.
  A descent over a KV train costs at most 16·4^q, since its reading
  is at most 4^(q+1). For incoming gap g this leaves a gap between
  g − 16·4^q and g ([`lin3e212_upper.bounded_down`](proof/e112_to_e216_room.v#L324)). The two descents
  on the line give both rear gaps directly ([`lin3h03_start.irr_started`](proof/e209_to_zq_tail.v#L43)).
  For opening depth z and exit size e ≥ z, the first descent, return and
  child cost at most 24, 40 and 64 times 4^z respectively. The last
  descent costs at most 16·4^e. Thus g − 144·4^e ≤ b ≤ g + 5·childP
  for the whole opening ([`lin3i26_open.open_to_exit`](proof/c5_to_c5_start.v#L208)).
  Start the first pair at i = 4 on a regular level and i = 5 on a line.
  Both leave an ordinary placement with no earlier token on this stripe.
  At the next landing j = 2 and m = i + 2 − 2j is 2 or 3.
  The sparse low digits agree for 2m + 3 places since 320 = 5·4³
  and the other term has 2m + 5 trailing zeroes. Already at m = 2,
  4⁷ ≥ 240(12m + 14). This bound grows fast enough at each further step
  ([`lin3e509_window.lower_window`](proof/lin3e509_window.v#L122)). Both openings therefore use the same
  merge. The first ordinary cycle pays for the climb. On a line, its
  exact debt and mass start the two rear trains ([`lin3e483_join.first_placement`](proof/e206_to_e618_low.v#L1072),
  [`lin3e494_cycle.early_cycle`](proof/e494_to_h10_route.v#L30)). The same three pairs work on later
  circuits ([`lin3e369_cycle.three_pairs`](proof/e227_to_e373_lift.v#L229)). Index each pair by its
  position i and require 4(i+2)+2k+8 ≤ PbK(k). The early estimates and
  the later crossing test supply the same landing and merge conditions
  ([`lin3e221_cross.early_merge`](proof/e227_to_e373_lift.v#L20), [`lin3e221_cross.late_cross`](proof/e227_to_e373_lift.v#L27)).
  Index the shift by its destination date Q and set b = indexO(o,Q).
  The first pair places the incoming token at b+8. The remaining three
  pairs give the same form of ascent at every date, including Q = 0
  ([`lin3e610_place.shift_return_word`](proof/e488_to_e607_rise.v#L190)).
  With incoming token v the pair leaves token amount(i). Before the train
  closes the gap satisfies 15g = 15(v − 2 − room_at(i)) − fee15(i)
  ([`lin3e486_align.wipe_at`](proof/e360_to_e496_extra.v#L137)). This holds on either side of alignment.
  There is room even at level five, where the first index lies one past
  alignment. The next pair has exactly the short gap remT(i + 2, 2).
  Every line therefore uses the same two pairs and the same return
  ([`lin3e360_open.from_pair`](proof/e197_to_e356_size.v#L232), [`lin3i26_open.prepare`](proof/c5_to_c5_start.v#L156)).
  For a V register of length q at a gap g of two or three, a marker, Db and Dd add a = 0, 1 and 2 pairs respectively. Each contact takes four cells and leaves potential at most q+g+3. The whole operation therefore fits in 4 + 4(q+g+4) + 12(q+a) cells. This one bound also guarantees the initial stack requirement ([`lin3e90_endv.contactV`](proof/e90_endv_to_endv.v#L120)).
  In an ordinary register or a V register, shedding a level with s rounds left spends 3s+12 cells plus the change in the length of the register, including its ending ([`lin3s3_vdesc.shed_balance`](proof/r2_to_r6_sym.v#L173)). The two final rounds contribute three cells each. The word they shed is six cells longer than the word that restarts the register.
  In the odd family, the credit at index s plus the number of occupied cells equals the size at index zero plus 3s ([`lin3d14_kappa.odd_cells`](proof/lin3d14_kappa.v#L119)). Expressing this sum in terms of the initial size at the next level gives the credit just before and just after shedding ([`lin3d14_kappa.odd_balance`](proof/lin3d14_kappa.v#L130)).
  The table uses one threshold T(q) = 2q + 2 + SW(q), where SW is the digit sum of the block at the top of the register ([`lin3d25_window.TN_eq`](proof/d25_to_s5_absorb.v#L25)). Its two coefficients are T+2 and 3T+2. A turn costs 2^(2q+3) + T(q) − T(q+1), so the threshold terms cancel at intermediate levels. The cumulative cost is 2L_q + 4 − T(q) when q is positive and zero at level zero ([`lin3m2_rcfg.KdF_eq`](proof/d25_to_s5_absorb.v#L292)).
  Both ordinary endings therefore have the same descent down to the last level ([`lin3e51_blife.descent`](proof/e17_to_e54_endl.v#L320)). The last level determines where the return starts. From there each pair on the stack gives the same six ones and a gap ([`lin3e51_wake.next_pair`](proof/e17_to_e54_endl.v#L387)). A short contact leaves the first gap three cells shorter. In the V case it spends the first round separately, within the same budget ([`lin3e133_vlife.VlifeC2`](proof/e126_to_e133_vlife.v#L232)).

  With one extra one after a frozen word, a V register takes the shorter descent
  at gap residue 1 and the full descent at residues 2 and 3. In all three cases a
  word of size x leaving a train of size p has a charged prefix of 8·Lp(p) + 4x + 19
  cells. The irregular K1 arrival has gap residue 2 and uses the same count
  ([`lin3e611_train.live_train`](proof/e84_to_e734_frozen.v#L404), [`lin3e621_contact.positive_contact`](proof/e84_to_e734_frozen.v#L598), [`lin3e203_force.front_train`](proof/e203_force_to_force.v#L20)).
  At residue 0 the frozen word extends the V word directly. Any suffix of the
  required length gives the lower bound on its value ([`lin3e609_death.suffix_credit`](proof/e84_to_e734_frozen.v#L463)).
  The first two walks of the child have lengths a+1 and a+3. The second loses
  six more cells than the first, exactly offsetting its two extra rounds.
  Both therefore cost 116·Lp(m) + 36. After the walks the parent only needs
  the child's run and an upper bound on its final register
  ([`lin3e71_cert.certW_m`](proof/e68_to_e71_cert.v#L586), [`lin3e31_cert.child_at`](proof/e31_cert_to_cert.v#L77)).
  A separate calculation supplies the register tables used by the proof. Coq checks 33,395 and 32,789 calls to the same move on the two starting tapes. Every call must succeed. The simulation leaves the continuation beyond the first blank gap untouched. Extra blanks and any following tape can therefore be supplied there ([`lin3e56_memo.seed_runs`](proof/e25_to_e67_next.v#L148)).
  Starting with a register of width M and a train of depth q gives a final register of width M+q+3. At the first marker the register can gain one digit while the train loses one level. A valid low window then extends by a final B. The suffix comparison for digits proves that the extended window stays valid ([`lin3e55_off.next_window`](proof/lin3e55_off.v#L16)). Given the input, the exact suffix determines the register value and counter ([`lin3e22_aend.read_end`](proof/e22_aend_to_aend.v#L487)). Forming the ending adds seven to the sum of the counter and the occupied cells in the word. At the prescribed width this sum and the word value supply the data for overflow, for the pass that produces the next stack, and for the child call ([`lin3e22_aend.registerE_ovf`](proof/e22_aend_to_aend.v#L650), [`lin3e55_aoff.registerE_pass`](proof/e29_to_e55_aoff.v#L69), [`lin3e67_pre.registerE_child`](proof/e25_to_e67_next.v#L469)).
  The child price cancels when the outgoing gap and the register total are added. The remaining offset is −2Y − 12p − 31 for a child argument Y and table width parameter p. For a = Lp(m) the table has p = 46a + 12 and Y = 80a + 28, so the offset is −53 − 178(4a + 1). The calculation includes the initial table at m = 0 ([`lin3e67_pre.child_offset`](proof/e25_to_e67_next.v#L462), [`lin3e69_lci.table_offset`](proof/e63_to_e72_lev.v#L193)).
  Put F = 4096·16^p. For m ≥ 1 the table price t has the form ⌊(U + 5R)/15⌋ + 6. The scaled child price U has leading term 22F², and the register contributes 0 ≤ R ≤ 64F. Both parities give 4F² + 100F ≤ 3t ≤ 5F² − 100F ([`lin3e69_step.table_price`](proof/e56_to_e71_step.v#L50), [`lin3e196_num.both_tA`](proof/e101_to_i18_meter.v#L320)). At a pinch entry this bounds the landing value between F²/3 and 2F²/3 ([`lin3e196_num.landing_bound`](proof/e101_to_i18_meter.v#L328)).
  The two columns of the next table share a tail. Increasing the input gap by x preserves the register total and increases the outgoing gap by x. Two runs on that tail, one at each required gap, therefore certify the next table ([`lin3e71_step.next_real`](proof/e56_to_e71_step.v#L192)).
  Parity determines the tail and how much gap is needed for a run ([`lin3e72_ind.prefixes`](proof/e56_to_e84_odd.v#L131)). The same rule starts at the level-2 table using the six-digit window and its seven-digit extension ([`lin3e71_step.real3`](proof/e56_to_e71_step.v#L299)), then continues through the sequence ([`lin3e72_ind.seqL`](proof/e56_to_e84_odd.v#L116)).
- **Levels 4 to 7, by laws, with their own numbers.** Most of the laws used here have the level as a variable, and many of them are those of section 4. Coq computes with the numbers of a level, for instance to decide which turn is the last, and at level 4 with descriptions of pieces of the tape, but it runs no machine step there.
  The row that the run meets right at the entry is called the **contact row**; it lies above the rows counted in section 4.

| level | kind | rows | root's date | last turn | dates of the rows |
|---|---|---|---|---|---|
| 4 | child | 0 | 49 | 49 | |
| 5 | line | 1 | 208 | 213 | 49 |
| 6 | pinch | 2 | - | - | -, 49 |
| 7 | fold | 3 | - | - | -, -, 49 |

A dash means the exact number is unnecessary here.

- **Level 4** ([`lin3zl4_end.level4_crossed`](proof/zl4_end_to_end.v#L115), starting at [`lin3zl4_end.opening4`](proof/zl4_end_to_end.v#L113)). Its opening is the same theorem as for the levels from 6 on ([`lin3e607_seed.window_seed`](proof/e602_to_zl4_start.v#L193)).
  - The first three visits are ascents. They leave the entire suffix
    unchanged, so the count used at the first contact is exactly the
    one from the opening ([`lin3zl4_one.contact_one4`](proof/zl4_clock_to_clock.v#L63)).
  - At level four, prices 0 and 1 form a pair in column zero. Prices 4 and 5
    form another in column two. Both pass the ordinary test for consecutive
    prices in a column ([`lin3ex6_wave.carried_hit`](proof/ex6_to_ex6_wave.v#L187)). The opening and final block use one plan at every ordinary level. Two visits prepare a pair, the next makes the exit, and any valid payment permits the last seven visits ([`lin3i13_top.ten_plan`](proof/e724_to_xv5_poly.v#L259), [`lin3zh2_arm.ten_calls`](proof/e573_to_e601_four.v#L221)).
  - After a call the root takes up to three idle steps, stopping at its next call or its own date, whichever comes first ([`lin3e786_clock.end_visits`](proof/e556_to_i44_tape.v#L906)). At level five the last call at 207 reaches 208 with no idle steps. At level four call 9 is at date 47. The root accepts that call and takes just one idle step, at 48. Its date is 49, also its last turn ([`lin3zl4_row.over4`](proof/lin3zl4_row.v#L23), [`lin3zl4_child.turn48`](proof/lin3zl4_child.v#L26), [`lin3zl4_child.turn_bad`](proof/lin3zl4_child.v#L22)). The payment on visit three funds the rise and the remaining visits. The same seven visits as at higher levels leave the register ready at visit ten ([`lin3i13_top.contact_plan`](proof/e724_to_xv5_poly.v#L194), [`lin3zl4_clock.join49_4c`](proof/zl4_clock_to_clock.v#L178)).
  - The two contacts leave a train, a plain register or a frozen register. Their two digits add at most three cells to the total width ([`lin3f49_tail.tail_any`](proof/e623_to_w03_size.v#L237)). Starting with 63,084 cells and adding 119,642 and 251,049 gives a range of 433,775 to 433,778 cells ([`lin3zl4_clock.rear4`](proof/zl4_clock_to_clock.v#L176)).
  - The child starts at date 49. The estimate for its first two gaps also applies at later child levels ([`lin3f10_entry.child_entry`](proof/e122_to_i44_rear.v#L736)). It crosses its own trail and the root row, reaches the contact row at FV and crosses the one row behind it ([`lin3f80_f74_low.ten_end`](proof/f80_to_zh8_top.v#L104)).
  - Each of the three suffixes gives a permitted opening for level 5. The register and head digit are (KV, 0), (K1, 1) or (KE, 0). Its height is one more than a number between 1,010,000 and 1,100,000 ([`lin3f83_class.kinds8`](proof/c5_to_f84_kind.v#L138), [`lin3zl4_end.firstLine`](proof/zl4_end_to_end.v#L111)). The cells consumed give an upper bound on the gap ([`lin3f85_top.paid_end`](proof/e209_to_zq_tail.v#L223)). A lower bound supplies the credit for this line and later ones ([`lin3x06_line.start_line`](proof/ex6u_to_xz5_up.v#L137)).
- **Level 5** ([`lin3c5_end.first_rear`](proof/c5_armed_to_end.v#L64)) is a line with one row. The dates below are dates of the root. The row is visited at every fourth of them, the contact row at every sixteenth.
  - *Dates 0 to 27.* The opening moves bring the machine to the common starting condition for a line ([`lin3i26_open.open_to_exit`](proof/c5_to_c5_start.v#L208)). Starting at date 11, four visits to the second row expose a short register at the right end of the tape ([`lin3e583_five.route_first`](proof/e318_to_i23_rows.v#L78)).
  - *Dates 27 to 47.* Here M = 0. The short exit takes one turn and three ordinary turns bring the root to date 31. The payment buys four visits to the second row. These take sixteen root turns, so the contact row is ready at date 47 ([`lin3e623_top.descend`](proof/e573_to_e601_four.v#L315), [`lin3c5_date28.level5_ten`](proof/c5_armed_to_end.v#L33)).
  - *Dates 47 to 208.* The same ten visits work on this line and all later lines. Two prepare the contact row, the third reaches the register at the rear, and seven more bring the root to date 207 ([`lin3zh2_arm.ten_base`](proof/e573_to_e601_four.v#L199), [`lin3c5_date28.level5_ten`](proof/c5_armed_to_end.v#L33)). The root then calls the second row, which pays at date 49 and advances to 50 ([`lin3xz1_pass.through_root`](proof/xy2_to_xz1_pass.v#L906)).
  - *The end.* At date 208 the root is over its ceiling for the first time and pays at once ([`lin3c5_root.root5`](proof/c5_root_to_root.v#L56), [`lin3c5_root.pays5`](proof/c5_root_to_root.v#L57)). The common stop test gives `CrossThree` on turn 213 and proves that this is the last turn ([`lin3c5_size.band5`](proof/c5_root_to_root.v#L23), [`lin3c5_size.turn5`](proof/c5_root_to_root.v#L26)). Since turn 212 precedes that cutoff, marker zero is still affordable at turn 213 ([`lin3c5_root.zero5`](proof/c5_root_to_root.v#L58)). At the stopping date 49 the second row can pay the toll even after dividing its mass by 16,336 ([`lin3xz1_state.at_stop`](proof/xy2_to_xz1_pass.v#L504)). The stack can therefore start its return at that date, one turn before deadline 50 ([`lin3xz1_state.resume`](proof/xy2_to_xz1_pass.v#L573), [`lin3e716_iter.walk_interval`](proof/e556_to_i44_tape.v#L169)). The same rule handles the walks on all lines, including this one. The last pass crosses the second row and the contact row and reaches the register at the right end ([`lin3yb1_stepM.sweep_stack`](proof/xy1_to_yb7_step.v#L35)).

  **How much width the first pinch needs.** From the opening through the return to the root, the proof for k−5 intervening rows includes the case of zero intervening rows at level 5 ([`lin3x06_line.line_open_ten26`](proof/ex6u_to_xz5_up.v#L170), [`lin3f49_tail.tenth`](proof/e623_to_w03_size.v#L265)). Write v for the register height minus one. The short exit gives v + 1,966,261 + 2. The contact adds 4,018,856 plus a correction of zero to two cells ([`lin3c5_date28.sizes28`](proof/c5_armed_to_end.v#L24), [`lin3v20_mid.far_window`](proof/c5_to_xv5_slot.v#L25)). Thus the suffix width lies between 6,990,000 and 7,100,000 cells ([`lin3c5_date28.width5`](proof/c5_armed_to_end.v#L32)). This narrower interval lies within the general suffix bounds at depth zero. The same calculation now provides room at every checkpoint ([`lin3f49_tail.tailWidth`](proof/e623_to_w03_size.v#L256), [`lin3v05_end.end_facts`](proof/e623_to_w03_size.v#L314), [`lin3yb1_stepM.step_ofE`](proof/xy1_to_yb7_step.v#L70)).
- **Level 6** is a pinch. The first application of [`lin3v11_rear.enter`](proof/v06_to_x47_face.v#L99) supplies its entry. The general root and stopping arguments already apply here ([`lin3ya6_proot.root_cases`](proof/xv5_to_yb1_mroot.v#L611), [`lin3ya5_stops.reg_stop`](proof/v20_to_ya5_stops.v#L919)).
  The contact at depth i has i+2 caller rows. Taking i = 0 gives the two rows of level 6. Both openings present a stack with ten visits, its full row and an unswept suffix ([`lin3f49_tail.tenth`](proof/e623_to_w03_size.v#L265)).
  A single account of the prices takes the register from the opening to that visit ([`lin3zh0_arrive.entrance`](proof/e623_to_w03_size.v#L70), [`lin3f49_tail.history_v`](proof/e623_to_w03_size.v#L272)).
  The exit uses the same sweep at depth zero as at every greater depth ([`lin3v11_rear.finish`](proof/v06_to_x47_face.v#L74)).
  For the contact price T and return width q, the ending height is q+7T+16 plus seven, eight or nine cells according to the front ([`lin3zh8_top.rearHeight`](proof/f80_to_zh8_top.v#L137)). It lies between 9T+23 and 23T+25. That gives the entry condition for the next level for every remainder of the gap modulo 4.
- **Level 7** is a fold. The entry condition ([`lin3v05_end.entAt`](proof/e623_to_w03_size.v#L331)) allows a frozen register as well as the ordinary case.
  At the tenth visit the same bound on the length of the remaining tape works on both sides ([`lin3f49_tail.history_v`](proof/e623_to_w03_size.v#L272)).
  Just as at level 6, [`lin3ze1_level.level_wide`](proof/xz1_to_ze1_level.v#L241) gives the next entry, here at level 8.
  The child at level 8 and the line at level 9 take the machine to the second checkpoint.

  The proof represents tape segments as lists of (symbol, count) pairs with counts given by formulas.
  At levels 4 and 5 the preceding root price stays below its ceiling, and the price
  of marker ⌊C/2⌋ already covers the toll at date C. Cancelling the common scale
  makes both comparisons small ([`lin3zh4_num.first_by_price`](proof/lin3zh4_num.v#L20)).
  Level 6 can use either outcome ([`lin3ya6_miss9.root_split`](proof/xv5_to_yb1_mroot.v#L523)).
  The bounds on root dates and stopping turns come from the same estimate, measured in units of 1/2000 of a bit.
  The plain multiplier and the marked multiplier add between 71,983 and 71,984 units and between 75,983 and 75,984 units respectively ([`lin3e547_rate`](proof/e311_to_e525_entry.v#L428)).
  Use the ordinary starting mass, which is 16,336 times the starting
  mass on the line ([`lin3h68_root.mass_scale`](proof/e445_to_i49_final.v#L508)). Multiply it by 2^P0K(k)
  and divide by the limiting mass.
  The ratio exceeds 2^(2k+167) and is at most 2^(2k+173). Use the lower endpoint
  on an accepted date and the upper one on a rejected date
  ([`lin3e547_bounds.root_bits`](proof/e311_to_e525_entry.v#L692), [`lin3e699_bound.turn_bits`](proof/e445_to_i49_final.v#L237)).
  To check the constants, take the plain and marked multipliers to the 125th power.
  After division by 2^4499 and 2^4749 respectively, both lie between 23/24 and 1.
  Sixteen groups lose less than one bit since 2·23^16 > 24^16
  ([`lin3e547_rate.band_test`](proof/e311_to_e525_entry.v#L455)).
- **Computation inside Coq** (`vm_compute` or `vm_cast_no_check`) occurs in the start, and
  for finite checks inside the general laws. Coq's virtual machine is therefore part of what is trusted. The number of files is given below.
- **Axioms:** the proof uses none, as `Print Assumptions` shows. BusyCoq's file of tactics (`LibTactics.v`) declares one, `inj_pair2`; the proof loads that file but does not use the axiom.
- **Not part of the proof:** the simulators and Python models used to find laws.

Size: 351 files with 91,770 lines and 6,370 lemmas and theorems; 50 of the files use `vm_compute` or `vm_cast_no_check`.

The 17 files of the base library, about 13,000 lines, are not counted.

Before grouping, 3.8 % of the lines are in modules loaded only to reach the first checkpoint.
The opening and the recurring cycle share modules accounting for 86.1 % of the lines.
These percentages count the dependencies of [`lin3c5_end`](proof/c5_armed_to_end.v#L48) for the opening and of the four modules in the table in section 3 for the cycle.

The proof was written by AI agents. Names are stage numbers, not descriptions. The first release (v1.0.0) had about 753,000 lines in 8,749 files;
unused parts, copies of the same argument and repeated headers have been removed since, the run is now evaluated only up to the opening of level 4, and small files were merged. The three conclusions about the machine are unchanged.

## 6. Where to start reading
1. Start with the [statement file](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v) beside this folder. It checks the twelve transitions, the blank tape and the definition of halting. It proves `nonhalt` by [`lin3ybc_final.never_halts`](proof/lin3ybc_final.v#L35) and prints the assumptions.

2. [`lin3ybc_final`](proof/lin3ybc_final.v) (file `proof/lin3ybc_final.v`) gives the starting condition, the four-level cycle and the conclusion `never_halts`.
3. [`lin3c5_end`](proof/c5_armed_to_end.v#L48) reaches the first checkpoint. [`lin3v11_rear`](proof/v06_to_x47_face.v#L13) defines the condition and takes it to the next pinch.
4. [`lin3xy2_rows.choose`](proof/xy2_to_xz1_pass.v#L677) gives the split of a row and [`lin3xz1_pass.stack`](proof/xy2_to_xz1_pass.v#L847) joins the rows. Then the step theorems in the table of section 3.

The machine type, the step relation and halting are BusyCoq's own definitions (`TM.v`, `BB62.v`, `Individual62.v` in `verify`).

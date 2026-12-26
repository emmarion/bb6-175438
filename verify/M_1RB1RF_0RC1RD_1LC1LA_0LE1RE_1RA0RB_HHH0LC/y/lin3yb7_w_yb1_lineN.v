(* lin3yb7_w_yb1_lineN (stage lin3yb1), written by work/lin3yb1/gen_lineN.py from lin3yb7_w_yb1_lineT.good_of and lin3yb7_w_yb1_line14.offG: rowsGood FROM ROW LAWS THAT ADMIT A ROW ONE DATE BEFORE ITS DEADLINE.
   good_ofN : row two owes rowLawN (and once more under edge3), the rows above it only lin3yb7_w_yb1_kindN.rowLawW.
   offNN    : offN without the two gaps (lin3yb7_date.cut_above).
   offN     : the same at the line's own last call, for a carry flag fl whose rows are row_carry; the dates are the line's.   Left: lin3yb7_w_yb1_line12.GAP_carry_low, lin3yb1_date.GAP_low_cut.   No level by itself, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3yb7_date.
From L3 Require lin3e9_unit lin3e584_row lin3ex6_open lin3h17_e546_gate lin3h05_origin lin3e227_upper lin3e573_order lin3e257_measured lin3h15_e504_hist lin3h92_meter lin3f27_link lin3f27_fold lin3x03_tape lin3x03_mid lin3x32_frame lin3x07_site lin3x10_leanroot lin3x31_empty lin3h68_root lin3ya3_z_xs4_line lin3ya7_exit lin3ya7_step lin3ya7_rest lin3xg2_level lin3xw5_facts lin3xw5_cover lin3xw5_use lin3ya1_rung lin3ex1_levels lin3yb1_grow lin3yb1_own lin3yb1_root lin3yb1_cover.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place lin3ex6u_base.
From L3 Require lin3yb1_line lin3yb1_kind lin3yb1_kind2 lin3yb1_rows2 lin3yb1_step2 lin3yb1_low lin3yb1_grow2 lin3yb1_date lin3xf3_ofree lin3ya3_rows lin3ya7_third.
From L3 Require Import lin3e35_kap lin3ex6u_y01h_free lin3yb1_cover.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootS := lin3yb1_root.rootS.
Local Notation rootGap := lin3yb1_root.rootGap.
Local Notation stepFrom := lin3ya7_rest.stepFrom.
Local Notation rowsGiven := lin3ya7_rest.rowsGiven.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Opaque lin3h68_root.rootDateL lastTurnL.
Local Notation ownGap := lin3yb1_line.ownGap.
Local Notation rowsGapL := lin3yb1_line.rowsGapL.
Local Notation rootX := lin3yb1_root.rootX.
Local Notation rootT := lin3yb1_own.rootT.
Local Notation rootPays := lin3yb1_root.rootPays.
Local Notation rowsBumpedG := lin3yb1_rows2.rowsBumpedG.
Local Notation row_tall := lin3yb1_kind2.row_tall.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
From L3 Require lin3yb7_w_yb1_ckind lin3yb1_grow3 lin3yb1_line2 lin3xx2_rest lin3xx2_cover lin3ya9_lcover lin3ya1_cond.
Local Notation leanStop := lin3xx2_rest.leanStop.
Local Notation rootGap2 := lin3yb1_line2.rootGap2.
Local Notation low3 := lin3yb1_line2.low3.
Local Notation LinePass := lin3ya3_z_xs4_line.LinePass.
Local Notation lateStop := lin3xw5_cover.lateStop.
Local Notation goneStop := lin3ya7_rest.goneStop.
From L3 Require lin3yb7_w_yb1_line3 lin3yb7_w_xy1_ckind.
Local Notation lineGap3 := lin3yb7_w_yb1_line3.lineGap3.
Local Notation GAP_carry_top := lin3yb7_w_yb1_line3.GAP_carry_top.
Local Notation GAP_carry_mid := lin3yb7_w_yb1_line3.GAP_carry_mid.
Local Notation GAP_carry_tied := lin3yb7_w_yb1_line3.GAP_carry_tied.
Local Notation GAP_carry_tall := lin3yb7_w_yb1_line3.GAP_carry_tall.
From L3 Require lin3yb7_w_xy1_line4 lin3e20_zone lin3e570_row lin3e41_fin lin3h22_values lin3xy2_step lin3xy2_low lin3yb7_w_xy2_kind lin3xw4_row lin3xv9_deep lin3xu2_core.
Local Notation ownGap4 := lin3yb7_w_xy1_line4.ownGap4.
Local Notation rowsGapL4 := lin3yb7_w_xy1_line4.rowsGapL4.
Local Notation rowsGivenM := lin3xy2_step.rowsGivenM.
From L3 Require lin3yb7_w_yb1_kindA lin3yb7_w_yb1_kind9 lin3yb7_w_yb1_lineR lin3yb7_w_yb1_lineF lin3yb7_w_yb1_line9 lin3yb7_w_yb1_edge5 lin3yb7_w_xy2_line lin3yb7_w_yb1_ckind6 lin3yb7_w_xz0_carry.
Local Notation row_carry := lin3yb1_kind.row_carry.
Local Notation GAP_rest := lin3yb7_w_xy2_line.GAP_rest.
Local Notation GAP_two_gone9 := lin3yb7_w_yb1_lineR.GAP_two_gone9.
From L3 Require lin3yb7_w_yb1_line10 lin3yb7_w_xz0_deep lin3yb7_w_xz0_flag lin3yb7_w_xz0_top.
From L3 Require lin3yb7_w_yb1_line11 lin3yb7_w_yb1_lineT.
From L3 Require lin3yb7_w_yb1_line12 lin3xy9_top lin3xy9_far lin3yb7_w_xy9_edge lin3yb7_w_xy9_plug.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation carry_low := lin3yb7_w_yb1_line12.carry_low.
Local Notation GAP_carry_low := lin3yb7_w_yb1_line12.GAP_carry_low.
Local Notation GAP_low_cut := lin3yb1_date.GAP_low_cut.
Local Notation GAP_near := lin3xy9_far.GAP_near.
From L3 Require lin3yb7_w_yb1_line13 lin3yb7_w_xz7_high lin3yb7_w_xz7_flag lin3xz5_up.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
From L3 Require lin3yb7_w_yb1_line14 lin3yb7_w_yb1_kindN lin3yb7_w_yb1_kindT lin3yb7_w_yb1_lineT.
Local Notation edge3 := lin3yb7_w_yb1_edge5.edge3.
Theorem good_ofN N : 9<=level N -> level N mod 4=1 -> let k:=level N in let m:=rootM k in
 lin3yb1_date.topDatesL k m /\ lin3yb1_date.lU k m 0<m -> forall cy:nat->bool,
 lin3yb7_w_yb1_kindT.rowLawN N m false (cy 0) 0 ->
 (forall j,S j+5<=k -> lin3yb1_date.lU k m (S j)<lin3yb1_date.lM k m (S j) -> lin3yb7_w_yb1_kindN.rowLawW N m (cy j) (cy (S j)) (S j)) ->
 (forall i,i+5<=k -> cy i=true -> lin3yb7_w_yb1_kindT.carryT N m i) -> (edge3 k -> lin3yb7_w_yb1_kindT.rowLawN N m true (cy 0) 0) -> lin3yb7_w_yb1_lineT.rowsGood N.
Proof.
 intros K9 K41 k m (Tp & NT) cy L1 Lw Cy L0. unfold m,k in *. clear m k. destruct (lin3yb7_date.cut_above (level N) (rootM (level N)) K9 Tp) as (c & CM & Mx & Ti).
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 assert (Lim:forall q,q<=4*rootM (level N)+11 -> @lin3h17_e546_gate.rootLimit true (level N) q) by (intros q H;apply (lin3yb1_own.own_limit N _ Kz K9 K41);lia).
 split;intros QE Hq.
 - exact (lin3yb7_w_yb1_kindN.rows_ofN N (rootM (level N)) c cy (conj K9 (le_n _)) (lin3yb1_own.own_open N K9) Lim Tp NT CM Ti L1 Lw Cy Mx
    (rootS (level N)) QE ltac:(lia) (lin3yb7_w_yb1_grow5.grow_own6 N _ (rootS (level N)) QE Kz K9 Tp Sr Hq) (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(lia))).
 - intro E3. specialize (L0 E3). destruct E3 as (T3 & _ & L3).
   assert (X15:(rootX (level N)<=15*X (level N))%Z) by (pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP (level N))) ltac:(lia));unfold lin3e772_index.chargeAt in L3;lia).
   exact (lin3yb7_w_yb1_kindN.bumped_ofN N (rootM (level N)) c cy (conj K9 (le_n _)) (lin3yb1_own.own_open N K9) Lim Tp NT CM Ti Lw Cy Mx
    (rootS (level N)) QE ltac:(lia) (lin3yb7_w_yb1_grow5.grow_own6 N _ (rootS (level N)) QE Kz K9 Tp Sr Hq) (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(lia)) L0
    (lin3yb7_w_xy1_kind2.four_two N (rootM (level N)) c (conj K9 (le_n _)) Lim Tp NT CM ltac:(lia) X15)).
Qed.
Section Off.
Variable N : nat.
Local Notation k := (level N).
Theorem offNN (fl:nat->bool) : 9<=k -> k mod 4=1 -> (forall i,fl i=true -> lin3yb1_kind.row_carry k (rootM k) i) ->
 lin3yb7_w_yb1_kindT.rowLawN N (rootM k) false (fl 0) 0 -> (lin3yb7_w_yb1_edge5.edge3 k -> lin3yb7_w_yb1_kindT.rowLawN N (rootM k) true (fl 0) 0) ->
 (forall j,S j+5<=k -> lU k (rootM k) (S j)<lM k (rootM k) (S j) -> lin3yb7_w_yb1_kindN.rowLawW N (rootM k) (fl j) (fl (S j)) (S j)) ->
 lin3yb7_w_yb1_lineT.rowsGood N.
Proof.
 intros K9 K41 FlagG L1 L2 Lw. set (m:=rootM k) in *. pose proof (lin3xy9_top.top_line k K9 : lin3yb1_date.topDatesL k m) as Tp.
 assert (NT:lU k m 0<m) by (pose proof (lin3xy9_far.two_far k K9) as T;change (lM k (rootM k) 0) with (S m) in T;fold m in T;lia).
 destruct (lin3yb7_date.cut_index_free k m K9 Tp) as (c & CM & Ti).
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec. fold m in Ec.
 assert (Lim:forall q,q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true k q) by (intros q H;apply (lin3yb1_own.own_limit N _ Kz K9 K41);lia).
 apply (good_ofN N K9 K41 (conj Tp NT) fl).
 - exact L1.
 - exact Lw.
 - intros i I C. pose proof (FlagG _ C) as (Lt & Cap & Sl). fold m. pose proof (lin3yb1_date.low49 k m K9 Tp i I) as L49.
   assert (I6:S i+5<=k).
   { destruct (Nat.eq_dec i (k-5)) as [E|N0];[exfalso|lia]. pose proof Tp as (_ & _ & _ & _ & E5 & M5). rewrite E in Lt. lia. }
   unfold lin3yb7_w_yb1_kindT.carryT. cbv zeta. split;[exact I6|]. split;[exact Lt|].
   split;[exact (lin3yb7_w_xz0_carry.mark_row N m c (conj K9 (le_n _)) (lin3yb1_own.own_open N K9) Lim Tp NT CM i ltac:(lia) Sl Cap)|].
   intro E. exact (lin3xz5_up.tie_pays k m i ltac:(lia) L49 (lin3yb7_w_yb1_lineT.slot_four (lU k m i) ltac:(lia) Sl) Lt E).
 - exact L2.
Qed.
Theorem offN (fl:nat->bool) : 9<=k -> k mod 4=1 -> (forall i,fl i=true -> lin3yb1_kind.row_carry k (rootM k) i) ->
 lin3yb7_w_yb1_kindT.rowLawN N (rootM k) false (fl 0) 0 -> (lin3yb7_w_yb1_edge5.edge3 k -> lin3yb7_w_yb1_kindT.rowLawN N (rootM k) true (fl 0) 0) ->
 (forall j,S j+5<=k -> lU k (rootM k) (S j)<lM k (rootM k) (S j) -> lin3yb7_w_yb1_kindN.rowLawW N (rootM k) (fl j) (fl (S j)) (S j)) ->
 ~GAP_carry_low k (rootM k) -> ~GAP_low_cut k (rootM k) -> lin3yb7_w_yb1_lineT.rowsGood N.
Proof. intros K9 K41 FlagG L1 L2 Lw _ _. exact (offNN fl K9 K41 FlagG L1 L2 Lw). Qed.
End Off.

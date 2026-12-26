(* lin3yb7_w_yb1_lineF (stage lin3yb1), header by work/lin3yb1/gen_line10.py, text by hand: lin3yb7_w_yb1_lineR.offG WITH THE CARRY FLAG AS AN ARGUMENT.
   RG k m i : the row gaps;  fl k m i : which rows carry.  offFN : rowsOff off lin3yb7_w_yb1_lineR.gapListN RG (no date gap); offF : off gapList RG.  They ask:
   LawF  : off RG a row not tied has a law with the flag fl (visited once more too, off lin3yb7_w_yb1_kind9.goneAt).
   FlagF : fl is true at rows of row_carry only (date 0 mod 4, unpaid, price up to AP).   A row_carry row with fl = false is allowed: its law says so.
   TiedF : a flagged row under a tied row is in RG.   GoneF : a row above a flagged row whose marker 0 is spent (goneAt) is in RG.
   What the flagged row owes (carryOK) comes from lin3yb7_w_xz0_carry.carry_owes.   No level by itself, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3yb7_date lin3xy9_top.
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
From L3 Require lin3yb7_w_yb1_kindA lin3yb7_w_yb1_kind9 lin3yb7_w_yb1_lineR lin3yb7_w_xz0_carry.
Local Notation row_carry := lin3yb1_kind.row_carry.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Section Gaps.
Variable RG : nat->nat->nat->Prop.
Variable fl : nat->nat->nat->bool.
Hypothesis LawF : forall n m b i,9<=level n -> i+5<=level n -> ~RG (level n) m i -> (b=true -> ~lin3yb7_w_yb1_kind9.goneAt (level n) m i) -> lU (level n) m i<lM (level n) m i -> lin3yb7_w_yb1_kindA.rowLaw n m b (fl (level n) m i) i.
Hypothesis FlagF : forall k m i,fl k m i=true -> row_carry k m i.
Hypothesis TiedF : forall k m i,fl k m i=true -> lU k m (S i)=lM k m (S i) -> RG k m i.
Hypothesis GoneF : forall k m i,fl k m i=true -> lin3yb7_w_yb1_kind9.goneAt k m (S i) -> RG k m (S i).
Variable N : nat.
Local Notation k := (level N).
Theorem offFN : 9<=k -> k mod 4=1 -> ~lin3yb7_w_yb1_lineR.gapListN RG k -> lin3yb7_w_yb1_lineR.rowsOff N.
Proof.
 intros K9 K41 NG. unfold lin3yb7_w_yb1_lineR.rowsOff. cbv zeta. unfold lin3yb7_w_yb1_lineR.gapListN in NG. cbv zeta in NG. set (m:=rootM k) in *.
 assert (Tp:lin3yb1_date.topDatesL k m) by exact (lin3xy9_top.top_line k K9).
 assert (NT:lU k m 0<m) by (destruct (lt_dec (lU k m 0) m) as [H|H];[exact H|exfalso;apply NG;do 2 right;unfold GAP_two_tie;lia]).
 assert (Ro:forall i,i+5<=k -> ~RG k m i) by (intros i I G;apply NG;left;exists i;exact (conj I G)).
 split;[exact (conj Tp NT)|]. destruct (lin3yb7_date.cut_index_free k m K9 Tp) as (c & CM & Ti).
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec. fold m in Ec.
 assert (Lim:forall q,q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true k q) by (intros q H;apply (lin3yb1_own.own_limit N _ Kz K9 K41);lia).
 exists (fl k m). split.
 { intros i I Lt. apply LawF;[exact K9|exact I|exact (Ro i I)| |exact Lt]. destruct i as [|j];[discriminate|]. cbn [lin3yb7_w_yb1_kindA.belowA]. intros C G. exact (Ro (S j) I (GoneF _ _ _ C G)). }
 split.
 { intros i I C. apply (lin3yb7_w_xz0_carry.carry_owes N m c (conj K9 (le_n _)) (lin3yb1_own.own_open N K9) Lim Tp NT CM i I (FlagF _ _ _ C)). intro E. exact (Ro i I (TiedF _ _ _ C E)). }
 intro E3. apply LawF;[exact K9|lia|exact (Ro 0 ltac:(lia))|intros _ G;apply NG;right;left;exact (conj E3 G)|]. change (lM k m 0) with (S m). lia.
Qed.
Theorem offF : 9<=k -> k mod 4=1 -> ~lin3yb7_w_yb1_lineR.gapList RG k -> lin3yb7_w_yb1_lineR.rowsOff N.
Proof. intros K9 K41 NG. apply (offFN K9 K41). intro G. exact (NG (lin3yb7_w_yb1_lineR.listN_in RG k G)). Qed.
End Gaps.

(* lin3xw8b_cover (lin3xw8b, 2026-12-25): THE ROOT COVER WITH THE THIN SET OF THE COLLISION CELL CUT TO WINDOWS OF POLYNOMIAL WIDTH.
   GAP_cell_thin7 : lin3xw8_cover.GAP_cell_thin with lin3xw8b_num.thin7 in place of thinRest;  thin7_old : it implies the old gap.
   root_cover7    : lin3xw8_cover.root_cover6 with that gap; the other four gaps are unchanged.  The good case ROOT_OK is a walk of the machine.
   Not a statement that the machine never halts. *)
From L3 Require lin3ya8_z_xt2_prod lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3xs6_z_e727_six lin3xs6_z_h97_link lin3xs6_z_v13_scan lin3xs6_z_i42_link lin3ya8_z_xu3_core lin3ya8_z_xu3_back lin3xu3_core.
From L3 Require lin3xt2_prod lin3xt2_site lin3xt2_read lin3xf1_root lin3x05_guard lin3x05_slot lin3x05_one lin3xe3_root lin3xu2_root lin3xu2_enter lin3xu9_visit lin3xu9_cast lin3xu9_res lin3xu3_back lin3xv7_num lin3xv7_read lin3v13_scan lin3v13_link lin3xs4_parts lin3w23_marker lin3e83_law lin3e727_six lin3i09_trail lin3h97_link lin3i03_meter lin3e716_iter lin3e720_land lin3e786_switch lin3e504_hist lin3e669_origin lin3e669_align lin3exk_root lin3exk_contact lin3xd0_row lin3xt9_core.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper lin3xv7_num.
From L3 Require Import lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut lin3e735_fee.middleFee lin3e288_reserve.save shortCost shortToken LpN lin3e504_hist.due.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation contact := lin3x05_guard.contact.
Local Notation slots := lin3e720_land.slots.
Local Notation low k := (lin3e257_measured.lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation bnE := lin3v07_zero.bnE.
From L3 Require lin3xv7_root lin3xu3_coll lin3e38_lvk lin3e724_tok lin3e722_place lin3e722_price lin3i24_root lin3xd0_room lin3e271_full lin3e42_fast lin3f23_bottom lin3e723_intro lin3e229_hit.
Local Open Scope Z_scope.
From L3 Require lin3xw8_read lin3xw8_fold lin3xw2_fold lin3xv7_cover lin3xv5_cover lin3xs4_parts lin3xv2_cover.
Local Open Scope nat_scope.
From L3 Require lin3xw8_root lin3xw8_pick lin3xv9_cover.
Local Open Scope nat_scope.
From L3 Require lin3xw8_cover lin3xw8b_num lin3xw8b_root.
Local Open Scope nat_scope.
Local Opaque lin3xw8b_num.thinF.
Section Gaps7.
Variable k : nat.
Local Notation X := (4^Z.of_nat (upperP k))%Z.
Local Notation A := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
Definition GAP_cell_thin7 : Prop := rootDate k mod 4=3 /\ (3999*X<150*A /\ 15*A<=472*X)%Z /\ lin3xw8b_num.thin7 (upperP k) (lin3xw8_root.restAt k).
End Gaps7.
Section Cover7.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Theorem cell_cover7 mm : lin3xs4_parts.Vis n0 mm -> C mod 4=3 -> (3999*4^Z.of_nat P<150*(12*Z.of_nat P+16+4*contact k))%Z -> (15*(12*Z.of_nat P+16+4*contact k)<=472*4^Z.of_nat P)%Z ->
 lin3ya8_z_xv2_cover.ROOT_OK n0 z mm \/ GAP_cell_thin7 k.
Proof.
 intros V M Lo Hi. pose proof (lin3xv5_cover.K7 n0 z Kz) as K.
 assert (Odd:C mod 2=1) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & _ & X3 & X0).
 assert (Cap:(contact k<=AP P)%Z).
 { pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.A_big P Rg) as Bg. lia. }
 destruct (lin3xv7_cover.rung_of n0 z Kz Odd Cap ltac:(lia)) as [(_ & On)|(H & _)];[|lia].
 destruct (lin3xv7_cover.rung_room n0 z Kz 0 ltac:(lia)) as (J1 & _).
 destruct (lin3xw8_cover.rest_facts k K M ltac:(lia) Cap On) as (L & Ne & Res & Up).
 destruct (lin3xw8b_num.pick7 P _ L Ne Res Up) as [T|RC].
 - right. split;[exact M|]. split;[lia|exact T].
 - left. exact (lin3xw8b_root.rung0_ok7 n0 z Kz P64 mm V M Lo Hi RC).
Qed.
(* the gap got smaller *)
Theorem thin7_old : GAP_cell_thin7 k -> lin3xw8_cover.GAP_cell_thin k.
Proof.
 intros (M & S2 & T). split;[exact M|]. split;[exact S2|]. destruct S2 as (Lo & Hi).
 pose proof (lin3xv5_cover.K7 n0 z Kz) as K.
 assert (Odd:C mod 2=1) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & _ & X3 & X0).
 assert (Cap:(contact k<=AP P)%Z).
 { pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.A_big P Rg) as Bg. lia. }
 destruct (lin3xv7_cover.rung_of n0 z Kz Odd Cap ltac:(lia)) as [(_ & On)|(H & _)];[|lia].
 destruct (lin3xv7_cover.rung_room n0 z Kz 0 ltac:(lia)) as (J1 & _).
 destruct (lin3xw8_cover.rest_facts k K M ltac:(lia) Cap On) as (L & Ne & _). exact (lin3xw8b_num.thin7_sub P _ L Ne T).
Qed.
Theorem root_cover7 mm : lin3xs4_parts.Vis n0 mm ->
 lin3ya8_z_xv2_cover.ROOT_OK n0 z mm \/ lin3xv2_cover.GAP_mid_one k \/ lin3xw8_cover.GAP_occ_three6 k \/ GAP_cell_thin7 k \/ lin3xv9_cover.GAP_thin_odd k \/ lin3xv2_cover.GAP_miss_even k.
Proof.
 intro V. destruct (lin3xw8_cover.root_cover6 n0 z Kz P64 mm V) as [O|[G|[G|[G|[G|G]]]]].
 - left. exact O.
 - right. left. exact G.
 - do 2 right. left. exact G.
 - destruct G as (M & (S1 & S2) & _). destruct (cell_cover7 mm V M S1 S2) as [O|T];[left;exact O|do 3 right;left;exact T].
 - do 4 right. left. exact G.
 - do 5 right. exact G.
Qed.
End Cover7.

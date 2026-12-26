(* lin3ya6_miss7 (stage lin3ya6): THE ROOT CLASSES WITH THE POLYNOMIAL WINDOWS OF lin3xw8b (thin7 for thinRest at the collision cell).
     cell_direct7  : C = 3 mod 4, 399.9 X < 15 A <= 472 X: a direct root (front FV), or lin3xw8b_cover.GAP_cell_thin7;
     root_classes7 : lin3ya6_miss.root_classes6 with that gap;   gap7_in : ROOTGAP7 is inside ROOTGAP6.  Level a variable, no cap. *)
From L3 Require lin3ya6_miss lin3xw8b_num lin3xw8b_root lin3xw8b_cover lin3xu2_row lin3ya6_class lin3ya6_proot lin3ya6_parts lin3xw8_cover lin3xw8_root lin3xw8_pick lin3xv9_cover lin3xv9_walk lin3xv9_high lin3xv9_three lin3xv9_deep lin3xv9_fall lin3xt2_site lin3xi2_seed lin3xu2_inst lin3e772_index lin3e42_fast lin3xv2_cover lin3xv5_cover lin3xv7_cover lin3xv7_root lin3xu2_core lin3xu2_seed lin3e774_residue lin3e775_seed lin3e83_law lin3e38_sz.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow lin3e525_tick lin3e227_upper.
From L3 Require Import lin3e573_order lin3e594_prefix lin3e668_law lin3e671_law lin3e259_index lin3e257_measured lin3e669_origin lin3e669_align lin3e669_entry lin3e672_lean lin3e673_free lin3e716_rear lin3e716_fields lin3e720_land lin3e786_switch lin3e786_fields lin3v09_root.
From L3 Require lin3e504_hist lin3e504_class lin3e91_chain lin3e318_three lin3e323_land lin3e323_base lin3e530_ledger lin3e544_head lin3e548_cut lin3e594_pass lin3e664_solid lin3e665_align lin3e672_budget lin3e675_drop lin3e679_cfz lin3e695_base lin3e695_drop lin3e717_cap lin3e720_law lin3i24_root lin3x05_guard lin3x05_one lin3x05_slot lin3xe3_num lin3xe3_walk lin3xe3_root lin3exi_walk lin3v10_slot.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt passGaps upperP slots tollL AP KR lin3exi_walk.leanRear secondOut lin3e540_touch.atDate.
Local Notation low k := (lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Local Notation contact := lin3x05_guard.contact.
Section Miss7.
Variables (n0 z:nat).
Local Notation k := (level (S n0)).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation AP := lin3e9_unit.AP.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e227_upper.tollL rootDate lin3e699_guard.lastTurn upperP lin3e9_unit.AP.
Theorem cell_direct7 : C mod 4=3 -> (3999*4^Z.of_nat P<150*(12*Z.of_nat P+16+4*contact k))%Z -> (15*(12*Z.of_nat P+16+4*contact k)<=472*4^Z.of_nat P)%Z -> lin3ya6_proot.rootDirect n0 z \/ lin3xw8b_cover.GAP_cell_thin7 k.
Proof.
 intros M Lo Hi. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. pose proof (lin3xv7_cover.odd_three _ M) as Odd.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & _ & X3 & X0).
 assert (Cap:(contact k<=AP P)%Z).
 { pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.A_big P Rg) as Bg. lia. }
 destruct (lin3xv7_cover.rung_of n0 z Kz Odd Cap ltac:(lia)) as [(_ & On)|(H & _)];[|lia].
 destruct (lin3xv7_cover.rung_room n0 z Kz 0 ltac:(lia)) as (J1 & _).
 destruct (lin3xw8_cover.rest_facts k K M ltac:(lia) Cap On) as (L & Ne & Res & Up).
 destruct (lin3xw8b_num.pick7 P _ L Ne Res Up) as [T|RC];[right;split;[exact M|split;[lia|exact T]]|left].
 intros mm St. pose proof (lin3ya6_proot.vis n0 z mm St) as V. exists (lin3xv7_root.casR k 0 FV). split.
 - destruct RC as [R|R];[exact (lin3xw8b_root.room0_walk7 n0 z mm Kz P64 BC M ltac:(lia) Cap On R V)|exact (lin3xw8b_root.rung0_walk7 n0 z mm Kz P64 BC M ltac:(lia) Cap On R V)].
 - exact (lin3ya6_class.rung_B n0 0 FV K Odd J1 Cap On).
Qed.
Definition ROOTGAP7 : Prop := lin3xv2_cover.GAP_mid_one k \/ lin3xw8_cover.GAP_occ_three6 k \/ lin3xw8b_cover.GAP_cell_thin7 k \/ lin3xv9_cover.GAP_thin_odd k \/ lin3xv2_cover.GAP_miss_even k.
Theorem root_classes7 : lin3ya6_proot.rootDirect n0 z \/ (C mod 4=3 /\ (4*contact k<=23*4^Z.of_nat P)%Z /\ lin3ya6_proot.rootAgain n0 z) \/ ROOTGAP7.
Proof.
 unfold ROOTGAP7. destruct (lin3ya6_miss.root_classes6 n0 z Kz P64) as [D|[A|[G|[G|[(M & S2 & _)|[G|G]]]]]];[left;exact D|right;left;exact A|do 2 right;left;exact G|do 3 right;left;exact G| |do 5 right;left;exact G|do 6 right;exact G].
 destruct (cell_direct7 M (proj1 S2) (proj2 S2)) as [D|T];[left;exact D|do 4 right;left;exact T].
Qed.
End Miss7.
Theorem gap7_in n0 z : level (S n0)=z+7 -> ROOTGAP7 n0 -> lin3ya6_miss.ROOTGAP6 n0.
Proof. intros Kz [G|[G|[G|[G|G]]]];unfold lin3ya6_miss.ROOTGAP6;[left;exact G|right;left;exact G|do 2 right;left;exact (lin3xw8b_cover.thin7_old n0 z Kz G)|do 3 right;left;exact G|do 4 right;exact G]. Qed.

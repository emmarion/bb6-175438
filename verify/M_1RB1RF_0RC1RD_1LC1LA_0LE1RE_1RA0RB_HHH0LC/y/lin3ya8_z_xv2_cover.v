(* lin3ya8_z_xv2_cover: lin3xv2_cover over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e573_order lin3e594_prefix lin3e669_align lin3e678_scale lin3e696_room lin3e712_rest lin3e716_seed lin3e787_pair lin3e787_shift lin3e787_visit lin3f01_enter lin3f01_trail lin3xe3_root.
From L3 Require lin3e259_index lin3e504_hist lin3e584_row lin3e670_initial lin3e671_law lin3e695_law lin3e756_wide lin3e786_switch lin3ex4_root lin3f27_link lin3i08_join lin3i22_rear lin3i42_link lin3v05_end lin3xs6_z_v15_faceg lin3v18_second lin3w03_size lin3xs6_z_w11_size lin3w48_c_w29_pinch lin3ya3_z_xs4_stop lin3xs4_product lin3ya3_z_xs4_product lin3xs4_parts.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
From L3 Require Import lin3e670_initial lin3e695_law.
From L3 Require Import lin3e699_guard.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e699_guard lin3e671_law.
From L3 Require Import lin3e786_switch.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end lin3e787_site.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e787_site lin3e716_iter.
From L3 Require lin3ya8_z_xt2_prod lin3xt2_even lin3ya8_z_xt2_even lin3xs4_roots lin3ya3_z_xs4_roots lin3xs4_product lin3ya3_z_xs4_product lin3xs4_parts lin3ya3_z_xs4_stop lin3x05_case lin3x05_site lin3x05_shape lin3x05_guard lin3w22_mid lin3w48_c_w43_level lin3w43_face lin3xh1_root lin3xh1_contact lin3xo5_root lin3w23_marker lin3w48_c_w18_pinch lin3ex4_root lin3xt7_root lin3e774_residue lin3e772_index lin3e9_unit lin3e227_upper lin3e83_law lin3e696_last lin3x05_shape lin3xv1_margin lin3w03_size lin3xs6_z_w11_size lin3w48_c_w29_pinch lin3i08_join lin3e786_switch.
From L3 Require Import lin3xv2_cover.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation lastPass := lin3xs6_z_v15_faceg.lastPass.
Local Notation secondLow := lin3v18_second.secondLow.
Local Notation contact := lin3x05_guard.contact.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Definition ROOT_OK (n0 z mm:nat) : Prop := exists Cr R,(StopOK (S n0) z mm -> lin3ya8_z_xt2_prod.WalkG n0 mm R) /\ lin3ya8_z_xt2_prod.RootLawG n0 Cr R.
Section Cover.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Lemma K7 : 7<=k. Proof. clear - Kz. lia. Qed.
Lemma Big : 2*(8*k+64)<=C. Proof. exact (lin3x05_shape.root_big n z Kz). Qed.
Lemma old_walk mm R : StopOK n z mm -> lin3ya3_z_xs4_product.RootOK n0 mm R -> lin3ya8_z_xt2_prod.WalkG n0 mm (lin3ya8_z_xt2_prod.ofOld n0 R).
Proof.
 intros St Ro. pose proof Ro as ((U0 & Up) & Uq & Hh & Fr & Pay & Gd).
 destruct St as (M & fr & qe & h & Lv & Sz). destruct Sz as (Nf & Hh' & (W1 & W2) & (V1 & V2) & (Q1 & Q2) & Cap).
 assert (Mm:S q<=mm<=S (S q)) by (destruct Lv as [(-> & _)|(-> & _)];lia).
 apply (lin3ya8_z_xt2_prod.old_root n0 mm R Mm Ro).
 destruct (lin3xs6_z_w11_size.stop_sizes n z qe h mm Kz Hh' Mm W1 W2) as (S1 & S3 & S4).
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf.
 destruct (Gd FE (Pnx P+39) 0 ltac:(discriminate) (le_n _)) as (_ & _ & _ & _ & Gv & _);[|exact Gv].
 assert (Gn:rowGrow d r (lin3xs4_product.rU R) mm<=rowGrow d r C mm+1).
 { destruct (Nat.eq_dec (lin3xs4_product.rU R) C) as [E|E];[rewrite E;lia|]. replace (lin3xs4_product.rU R) with (S C) by lia. replace mm with (S (mm-1)) by lia. apply lin3w48_c_w29_pinch.grow_next. lia. }
 clear - S1 S4 Lu Gn. lia.
Qed.
Lemma old_law Cr R : lin3xs4_parts.RootLaw n0 Cr R -> lin3ya8_z_xt2_prod.RootLawG n0 Cr (lin3ya8_z_xt2_prod.ofOld n0 R).
Proof. intros L U c At. exact (L U c At). Qed.
Lemma old_ok mm Cr R : (lin3xs4_parts.Vis n0 mm -> lin3ya3_z_xs4_product.RootOK n0 mm R) -> lin3xs4_parts.RootLaw n0 Cr R -> ROOT_OK n0 z mm.
Proof.
 intros Ro L. exists Cr,(lin3ya8_z_xt2_prod.ofOld n0 R). split;[|exact (old_law Cr R L)].
 intro St. apply (old_walk mm R St). apply Ro. destruct St as (M & fr & qe & h & [(-> & _)|(-> & J & _)] & _);[left;reflexivity|right;exact (conj eq_refl J)].
Qed.
Theorem first_ok mm : lin3e695_law.rootFirst k C -> ROOT_OK n0 z mm.
Proof.
 intro F. destruct (lin3w48_c_w18_pinch.root_front k C K7 (lin3e671_law.root_date k K7) ltac:(pose proof Big;lia)) as (f & Fr).
 destruct (lin3xs4_roots.first_law n0 z Kz f F) as (L & _). exact (old_ok mm C _ (lin3ya3_z_xs4_roots.first_root n0 z Kz P64 Big f mm F Fr) L).
Qed.
Theorem extra_ok mm : ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> ROOT_OK n0 z mm.
Proof.
 intros NF Fu. destruct (lin3w48_c_w18_pinch.root_front k C K7 (lin3e671_law.root_date k K7) ltac:(pose proof Big;lia)) as (f & Fr).
 destruct (lin3xs4_roots.extra_law n0 z Kz f NF Fu) as (L & _). exact (old_ok mm C _ (lin3ya3_z_xs4_roots.extra_root n0 z Kz P64 Big f mm NF Fu Fr) L).
Qed.
Theorem void_ok mm : lin3e670_initial.rootEmpty k C -> ROOT_OK n0 z mm.
Proof.
 intro Em. destruct (lin3ex4_root.void_front n0 z Kz Big Em) as (g & Fg).
 destruct (lin3xs4_roots.void_law n0 z Kz g Em) as (L & _). exact (old_ok mm C _ (lin3ya3_z_xs4_roots.void_root n0 z Kz P64 Big g mm Em Fg) L).
Qed.
Theorem occ_ok mm f : lin3w43_face.enterOcc n -> C mod 2=1 -> (contact k<=lin3e9_unit.AP P)%Z -> (contact k<=4*4^Z.of_nat P)%Z -> lin3xs4_roots.occFront n0 f -> ROOT_OK n0 z mm.
Proof.
 intros En Od XA X4 Ff. apply (old_ok mm (S C) (lin3xs4_roots.occR n0 f));[|exact (lin3xs4_roots.occ_law n0 f En)].
 intro V. apply (lin3ya3_z_xs4_roots.occ_root n0 z Kz P64 Big f mm Od XA);[pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia));lia|exact Ff|].
 destruct V as [E|(E & Pos)];[left;exact E|right;exact (conj E (conj Pos X4))].
Qed.
Theorem wide_ok : C mod 4=1 -> lin3xh1_contact.highW k -> ROOT_OK n0 z (S q).
Proof.
 intros M W. destruct (lin3xh1_root.facts_w k K7 M W) as (Pr & XA & X5).
 assert (Od:C mod 2=1) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 apply (old_ok (S q) (S C) (lin3xs4_roots.occR n0 F1));[|exact (lin3xs4_roots.occ_law n0 F1 (lin3w43_face.enter_high n K7 M Pr))].
 intros _. exact (lin3ya3_z_xs4_roots.occ_root n0 z Kz P64 Big F1 (S q) Od XA X5 (or_introl (conj M eq_refl)) (or_introl eq_refl)).
Qed.
Theorem even_ok mm : C mod 2=0 -> lin3xt2_even.evenBand k -> ROOT_OK n0 z mm.
Proof.
 intros Ev Bd. exists C,(lin3xt2_even.evenR k). split;[|exact (lin3xt2_even.even_law n0 K7 Ev (proj1 Bd))].
 intro St. apply (lin3ya8_z_xt2_even.even_walk n0 z mm Kz P64 Big ltac:(pose proof (lin3xv1_margin.root_margin3 k K7);lia) Ev Bd).
 destruct St as (M & fr & qe & h & [(-> & _)|(-> & J & _)] & _);[left;reflexivity|right;exact (conj eq_refl J)].
Qed.
Lemma odd_mod4 : C mod 2=1 -> C mod 4=1 \/ C mod 4=3.
Proof. intro O. pose proof (Nat.div_mod_eq C 4). pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 4 ltac:(lia)). lia. Qed.
Lemma X_big : (3*Z.of_nat P+12<8*4^Z.of_nat P)%Z.
Proof. pose proof (lin3xe3_root.big_up k K7) as B. pose proof (lin3w22_mid.upper_big k K7) as U. lia. Qed.
Theorem root_cover mm : lin3xs4_parts.Vis n0 mm ->
 ROOT_OK n0 z mm \/ GAP_mid_one k \/ GAP_occ_one k \/ GAP_occ_three k \/ GAP_miss_odd k \/ GAP_miss_even k \/ COUPLED_K3 k \/ COUPLED_K6 n0 mm.
Proof.
 intro V. pose proof K7 as K. pose proof X_big as XB. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)) as X0.
 destruct (first_dec k C) as [F|NF];[left;exact (first_ok mm F)|].
 assert (Fu:lin3e696_last.rootFull k C <-> (lin3e227_upper.tollL P<=contact k)%Z) by (unfold lin3e696_last.rootFull,contact;cbv zeta;rewrite lin3i08_join.root_scale;reflexivity).
 destruct (Z_le_gt_dec (lin3e227_upper.tollL P) (contact k)) as [T|T];[left;exact (extra_ok mm NF (proj2 Fu T))|].
 destruct (Nat.eq_dec (C mod 2) 0) as [Ev|Od].
 -
   destruct (Z_le_gt_dec (contact k) (lin3e9_unit.AP P)) as [XA|XA].
   { left. apply void_ok. split;[exact Ev|exact XA]. }
   destruct (Z_le_gt_dec (100*contact k) (1066*4^Z.of_nat P)) as [B|B].
   { left. apply (even_ok mm Ev). split;[split;lia|exact B]. }
   do 5 right. left. split;[exact Ev|split;lia].
 - assert (O:C mod 2=1) by (pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia). clear Od.
   destruct (Z_le_gt_dec (contact k) (lin3e9_unit.AP P)) as [XA|XA];[|do 4 right;left;split;[exact O|split;lia]].
   destruct (Z_le_gt_dec (12*Z.of_nat P+16+4*contact k) (16*4^Z.of_nat P)) as [A16|A16].
   + destruct (lin3xt7_root.occ_tri k O A16) as [L|[Mi|H]]; destruct (odd_mod4 O) as [M|M].
     * destruct (lin3x05_case.case_one k K M L) as (Cs & X4). left.
       exact (occ_ok mm lin3f27_link.F1 (fun U c=>lin3x05_site.occ_site n U c K Cs) O XA X4 (or_introl (conj M eq_refl))).
     * destruct (lin3e786_switch.secondToll k) eqn:Tl;[|do 6 right;left;split;[exact M|split;[split;[exact XA|exact A16]|exact Tl]]].
       destruct (lin3x05_shape.occ_root_low n z Kz M L Tl (lin3w23_marker.last_marker k K P64)) as (Cs & X4 & _). left.
       exact (occ_ok mm FE (fun U c=>lin3x05_site.occ_site n U c K Cs) O XA X4 (or_intror (conj M eq_refl))).
     * right. left. split;[exact M|]. unfold lin3w22_mid.midBand,lin3e774_residue.middle,lin3e774_residue.scale,lin3e772_index.chargeAt in Mi. rewrite lin3i08_join.root_scale in Mi. exact Mi.
     * destruct (lin3e786_switch.secondToll k) eqn:Tl;[|do 6 right;left;split;[exact M|split;[split;[exact XA|exact A16]|exact Tl]]].
       destruct (lin3x05_shape.occ_root_middle n z Kz M Mi Tl (lin3w23_marker.last_marker k K P64)) as (Cs & X4 & _). left.
       exact (occ_ok mm FE (fun U c=>lin3x05_site.occ_site n U c K Cs) O XA X4 (or_intror (conj M eq_refl))).
     * destruct (lin3w48_c_w43_level.high_facts k K M H) as (Pr & XA' & X4). left.
       exact (occ_ok mm F1 (lin3w43_face.enter_high n K M Pr) O XA X4 (or_introl (conj M eq_refl))).
     * destruct (lin3e786_switch.secondToll k) eqn:Tl;[|do 6 right;left;split;[exact M|split;[split;[exact XA|exact A16]|exact Tl]]].
       destruct (lin3xo5_root.occ_root_high n z Kz M H Tl (lin3w23_marker.last_marker k K P64)) as (Cs & X4 & _). left.
       exact (occ_ok mm FE (fun U c=>lin3x05_site.occ_site n U c K Cs) O XA X4 (or_intror (conj M eq_refl))).
   + destruct (odd_mod4 O) as [M|M];[|do 3 right;left;split;[exact M|split;lia]].
     destruct (Z_le_gt_dec (12*Z.of_nat P+16+4*contact k) (22*4^Z.of_nat P)) as [A22|A22];[|do 2 right;left;split;[exact M|split;lia]].
     destruct V as [E|(E & _)].
     * left. rewrite E. apply (wide_ok M). unfold lin3xh1_contact.highW,lin3e772_index.chargeAt. cbv zeta. rewrite lin3i08_join.root_scale. lia.
     * do 7 right. unfold COUPLED_K6. cbv zeta. split;[exact M|split;[lia|exact E]].
Qed.
End Cover.

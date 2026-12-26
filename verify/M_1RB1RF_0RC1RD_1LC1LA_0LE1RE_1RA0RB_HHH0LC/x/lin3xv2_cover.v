From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e690_price lin3e695_law lin3e699_guard lin3e705_end lin3e714_train lin3e716_iter lin3e716_rear lin3e717_paid lin3e720_land lin3e729_inner lin3e729_slots lin3e756_wide lin3e769_width lin3e774_inside lin3e785_join lin3e786_fields lin3e786_switch lin3e787_site lin3e93_sweep lin3ex4_pass lin3ex4_root lin3f27_fold lin3f27_link lin3f34_rows lin3f49_tail lin3h97_link lin3i03_meter lin3i08_join lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i21_kind lin3i22_rear lin3i42_link lin3i42_low lin3i44_tape lin3i47_put lin3i48_level lin3i48_shape lin3i49_final lin3i49_form lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v05_step lin3v06_coarse lin3v06_grow lin3v08_fold lin3v10_fold lin3v11_rear lin3v11_tielevel lin3v13_link lin3v13_scan lin3v14_face lin3v15_empty lin3v15_faceg lin3v15_root lin3v18_facew lin3v18_second lin3w03_size lin3w11_size lin3w12_guards lin3w12_rowg lin3w48_c_w12_level lin3w48_c_w17_rest lin3w48_c_w29_pinch lin3x47_face lin3x47_link lin3xb7_link lin3xi2_face lin3xi2_gone lin3xi2_link lin3xi2_num lin3xi2_rear lin3xi2_seed lin3xi2_shift lin3xi2_site lin3xi2_spent lin3xi2_visit lin3xs4_stop lin3xs4_product lin3xs4_parts lin3e786_test.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e670_initial lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end lin3e787_site.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e787_site lin3e716_iter.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation lastPass := lin3v15_faceg.lastPass.
Local Notation secondLow := lin3v18_second.secondLow.
From L3 Require lin3xt2_prod lin3xt2_even lin3xt2_root lin3xs4_roots lin3xs4_product lin3xs4_parts lin3xs4_stop lin3x05_case lin3x05_site lin3x05_shape lin3x05_cross lin3x05_guard lin3w22_mid lin3w48_c_w43_level lin3w43_face lin3xh1_root lin3xh1_contact lin3xo5_root lin3w23_marker lin3w48_c_w18_pinch lin3ex4_root lin3xt7_root lin3e774_residue lin3e772_index lin3e9_unit lin3e227_upper lin3e83_law lin3e696_last lin3x05_shape lin3xv1_margin lin3w03_size lin3w11_size lin3w48_c_w29_pinch lin3v13_scan lin3i08_join lin3e786_switch lin3e570_row.
(* lin3xv2_cover (stage lin3xv2, COVER-ROOT; docs/OPEN.md step C1, ROOT coordinate, regular route = pinch and fold).
   root_cover: at every regular level n = S n0, k = level n = z+7, 64 <= pK k, for every visit count mm the stop may leave (Vis), the level's own root
   (date C = rootDate k, contact x = lin3x05_guard.contact k, P = upperP k, X = 4^P, charge A = 12 P + 16 + 4 x) is
     ROOT_OK  (a root part of lin3xt2_prod's generalised product: WalkG at mm given the stop, and RootLawG from the date Cr row two is seen from)
     \/ one of five GAPs (explicit inequalities in x, A, X, the date residue)  \/ one of two COUPLED windows (K3, K6 of work/integration/PLAN.md).
   No level cap, no number width.  The proof is a case split on the root's kind with trichotomy at each edge; every law is called by name.
   Not a statement that the machine never halts. *)
Local Notation contact := lin3x05_guard.contact.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation StopOK := lin3xs4_stop.StopOK.
Section Gaps.
Variable k : nat.
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation x := (contact k).
Local Notation X := (4^Z.of_nat (upperP k))%Z.
Local Notation A := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
(* occupied root at C = 1 mod 4 in the middle band 112/15 X < A < 8 X + 3 P + 12: no law (the merge at 1 mod 4 is mergeRange, the retry starts at 8 X + 3 P + 12) *)
Definition GAP_mid_one : Prop := C mod 4=1 /\ (112*X<15*A /\ A<8*X+3*Z.of_nat P+12)%Z.
(* occupied root at C = 1 mod 4 above the wide law: 22 X < A, x <= AP (about 5.5 X < x <= 8 X; MAP's Occ8) *)
Definition GAP_occ_one : Prop := C mod 4=1 /\ (22*X<A /\ x<=lin3e9_unit.AP P)%Z.
(* occupied root at C = 3 mod 4 above High: 16 X < A, x <= AP (about 4 X < x <= 8 X).  Law exists for x <= 23/4 X, bridge missing: lin3exk_carry.occupied_three23 (asks mergePrice and a walk of row two from C to C+1) *)
Definition GAP_occ_three : Prop := C mod 4=3 /\ (16*X<A /\ x<=lin3e9_unit.AP P)%Z.
(* missing root at an odd date: AP < x < toll.  Laws exist in the older form rootAtB, bridge missing: lin3exi_root.root_leanU (x >= 26/3 X), lin3xe3_root.root_lean2 (148's band), lin3xu2_root.root_cascade / root_high / root_lean *)
Definition GAP_miss_odd : Prop := C mod 2=1 /\ (lin3e9_unit.AP P<x<lin3e227_upper.tollL P)%Z.
(* missing root at an even date above the reading's band: 10.66 X < x < toll.  Root step proved (lin3xt2_root.root_leanE), reading missing *)
Definition GAP_miss_even : Prop := C mod 2=0 /\ (1066*X<100*x /\ x<lin3e227_upper.tollL P)%Z.
(* K3: occupied root at C = 3 mod 4 with A <= 16 X: the laws ask row two's toll paid (secondToll, inside occCase) *)
Definition COUPLED_K3 : Prop := C mod 4=3 /\ (x<=lin3e9_unit.AP P /\ A<=16*X)%Z /\ lin3e786_switch.secondToll k=false.
End Gaps.
(* K6: occupied root at C = 1 mod 4 with 16 X < A <= 22 X (about 4 X .. 5.5 X): the law (wide root) holds only under a ONE-visit stop *)
Definition COUPLED_K6 (n0 mm:nat) : Prop := let k:=level (S n0) in rootDate k mod 4=1 /\
 (16*4^Z.of_nat (upperP k)<12*Z.of_nat (upperP k)+16+4*contact k<=22*4^Z.of_nat (upperP k) /\ contact k<=lin3e9_unit.AP (upperP k))%Z /\ mm=S (S (lastTurn k)).
(* the root part, in the most general proved form: lin3xt2_prod's rootG *)
Definition ROOT_OK (n0 z mm:nat) : Prop := exists Cr R,(StopOK (S n0) z mm -> lin3xt2_prod.WalkG n0 mm R) /\ lin3xt2_prod.RootLawG n0 Cr R.
(* copied from lin3xv1_kid.first_dec, so that this file does not import the stop stages lin3xs8 / lin3xu9 *)
Lemma first_dec k C : lin3e695_law.rootFirst k C \/ ~lin3e695_law.rootFirst k C.
Proof.
 unfold lin3e695_law.rootFirst. cbv zeta. set (a:=lin3e227_upper.tollL _). set (b:=lin3e570_row.rowPrice _ _ _). set (c:=lin3e9_unit.AP _).
 destruct (Z_le_gt_dec a b);[left;left;assumption|]. destruct (Nat.eq_dec (C mod 2) 1) as [E|E];[|right;intros [H|[H _]];[lia|contradiction]].
 destruct (Z_lt_le_dec c b);[left;right;split;assumption|right;intros [H|[_ H]];lia].
Qed.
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
(* BRIDGE: every root of lin3xs4 is a root of lin3xt2_prod, given the stop (the guard size comes from the stop's sizes, as in lin3xs4_product.product_level) *)
Lemma old_walk mm R : StopOK n z mm -> lin3xs4_product.RootOK n0 mm R -> lin3xt2_prod.WalkG n0 mm (lin3xt2_prod.ofOld n0 R).
Proof.
 intros St Ro. pose proof Ro as ((U0 & Up) & Uq & Hh & Fr & Pay & Gd).
 destruct St as (M & fr & qe & h & Lv & Sz). destruct Sz as (Nf & Hh' & (W1 & W2) & (V1 & V2) & (Q1 & Q2) & Cap).
 assert (Mm:S q<=mm<=S (S q)) by (destruct Lv as [(-> & _)|(-> & _)];lia).
 apply (lin3xt2_prod.old_root n0 mm R Mm Ro).
 destruct (lin3w11_size.stop_sizes n z qe h mm Kz Hh' Mm W1 W2) as (S1 & S3 & S4).
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf.
 destruct (Gd FE (Pnx P+39) 0 ltac:(discriminate) (le_n _)) as (_ & _ & _ & _ & Gv & _);[|exact Gv].
 assert (Gn:rowGrow d r (lin3xs4_product.rU R) mm<=rowGrow d r C mm+1).
 { destruct (Nat.eq_dec (lin3xs4_product.rU R) C) as [E|E];[rewrite E;lia|]. replace (lin3xs4_product.rU R) with (S C) by lia. replace mm with (S (mm-1)) by lia. apply lin3w48_c_w29_pinch.grow_next. lia. }
 clear - S1 S4 Lu Gn. lia.
Qed.
Lemma old_law Cr R : lin3xs4_parts.RootLaw n0 Cr R -> lin3xt2_prod.RootLawG n0 Cr (lin3xt2_prod.ofOld n0 R).
Proof. intros L U c At. exact (L U c At). Qed.
Lemma old_ok mm Cr R : (lin3xs4_parts.Vis n0 mm -> lin3xs4_product.RootOK n0 mm R) -> lin3xs4_parts.RootLaw n0 Cr R -> ROOT_OK n0 z mm.
Proof.
 intros Ro L. exists Cr,(lin3xt2_prod.ofOld n0 R). split;[|exact (old_law Cr R L)].
 intro St. apply (old_walk mm R St). apply Ro. destruct St as (M & fr & qe & h & [(-> & _)|(-> & J & _)] & _);[left;reflexivity|right;exact (conj eq_refl J)].
Qed.
(* the five root kinds with a law, each by name *)
Theorem first_ok mm : lin3e695_law.rootFirst k C -> ROOT_OK n0 z mm.
Proof.
 intro F. destruct (lin3w48_c_w18_pinch.root_front k C K7 (lin3e671_law.root_date k K7) ltac:(pose proof Big;lia)) as (f & Fr).
 destruct (lin3xs4_roots.first_law n0 z Kz f F) as (L & _). exact (old_ok mm C _ (lin3xs4_roots.first_root n0 z Kz P64 Big f mm F Fr) L).
Qed.
Theorem extra_ok mm : ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> ROOT_OK n0 z mm.
Proof.
 intros NF Fu. destruct (lin3w48_c_w18_pinch.root_front k C K7 (lin3e671_law.root_date k K7) ltac:(pose proof Big;lia)) as (f & Fr).
 destruct (lin3xs4_roots.extra_law n0 z Kz f NF Fu) as (L & _). exact (old_ok mm C _ (lin3xs4_roots.extra_root n0 z Kz P64 Big f mm NF Fu Fr) L).
Qed.
Theorem void_ok mm : lin3e670_initial.rootEmpty k C -> ROOT_OK n0 z mm.
Proof.
 intro Em. destruct (lin3ex4_root.void_front n0 z Kz Big Em) as (g & Fg).
 destruct (lin3xs4_roots.void_law n0 z Kz g Em) as (L & _). exact (old_ok mm C _ (lin3xs4_roots.void_root n0 z Kz P64 Big g mm Em Fg) L).
Qed.
Theorem occ_ok mm f : lin3w43_face.enterOcc n -> C mod 2=1 -> (contact k<=lin3e9_unit.AP P)%Z -> (contact k<=4*4^Z.of_nat P)%Z -> lin3xs4_roots.occFront n0 f -> ROOT_OK n0 z mm.
Proof.
 intros En Od XA X4 Ff. apply (old_ok mm (S C) (lin3xs4_roots.occR n0 f));[|exact (lin3xs4_roots.occ_law n0 f En)].
 intro V. apply (lin3xs4_roots.occ_root n0 z Kz P64 Big f mm Od XA);[pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia));lia|exact Ff|].
 destruct V as [E|(E & Pos)];[left;exact E|right;exact (conj E (conj Pos X4))].
Qed.
Theorem wide_ok : C mod 4=1 -> lin3xh1_contact.highW k -> ROOT_OK n0 z (S q).
Proof.
 intros M W. destruct (lin3xh1_root.facts_w k K7 M W) as (Pr & XA & X5).
 assert (Od:C mod 2=1) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 apply (old_ok (S q) (S C) (lin3xs4_roots.occR n0 F1));[|exact (lin3xs4_roots.occ_law n0 F1 (lin3w43_face.enter_high n K7 M Pr))].
 intros _. exact (lin3xs4_roots.occ_root n0 z Kz P64 Big F1 (S q) Od XA X5 (or_introl (conj M eq_refl)) (or_introl eq_refl)).
Qed.
Theorem even_ok mm : C mod 2=0 -> lin3xt2_even.evenBand k -> ROOT_OK n0 z mm.
Proof.
 intros Ev Bd. exists C,(lin3xt2_even.evenR k). split;[|exact (lin3xt2_even.even_law n0 K7 Ev (proj1 Bd))].
 intro St. apply (lin3xt2_even.even_walk n0 z mm Kz P64 Big ltac:(pose proof (lin3xv1_margin.root_margin3 k K7);lia) Ev Bd).
 destruct St as (M & fr & qe & h & [(-> & _)|(-> & J & _)] & _);[left;reflexivity|right;exact (conj eq_refl J)].
Qed.
Lemma mod4_odd a : C mod 4=a -> a=1 \/ a=3 -> C mod 2=1.
Proof. intros M H. pose proof (Nat.div_mod_eq C 4). pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). lia. Qed.
Lemma odd_mod4 : C mod 2=1 -> C mod 4=1 \/ C mod 4=3.
Proof. intro O. pose proof (Nat.div_mod_eq C 4). pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 4 ltac:(lia)). lia. Qed.
Lemma X_big : (3*Z.of_nat P+12<8*4^Z.of_nat P)%Z.
Proof. pose proof (lin3xe3_root.big_up k K7) as B. pose proof (lin3w22_mid.upper_big k K7) as U. lia. Qed.
(* THE COVER, root coordinate, regular route (pinch and fold; no premise on the route) *)
Theorem root_cover mm : lin3xs4_parts.Vis n0 mm ->
 ROOT_OK n0 z mm \/ GAP_mid_one k \/ GAP_occ_one k \/ GAP_occ_three k \/ GAP_miss_odd k \/ GAP_miss_even k \/ COUPLED_K3 k \/ COUPLED_K6 n0 mm.
Proof.
 intro V. pose proof K7 as K. pose proof X_big as XB. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)) as X0.
 destruct (first_dec k C) as [F|NF];[left;exact (first_ok mm F)|].
 assert (Fu:lin3e696_last.rootFull k C <-> (lin3e227_upper.tollL P<=contact k)%Z) by (unfold lin3e696_last.rootFull,contact;cbv zeta;rewrite lin3i08_join.root_scale;reflexivity).
 destruct (Z_le_gt_dec (lin3e227_upper.tollL P) (contact k)) as [T|T];[left;exact (extra_ok mm NF (proj2 Fu T))|].
 destruct (Nat.eq_dec (C mod 2) 0) as [Ev|Od].
 - (* even date *)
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

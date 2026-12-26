From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xv1_date lin3xv1_margin lin3xv1_cover lin3xv1_kid lin3xu1_kid lin3xs4_kid lin3xs9_kid lin3xs9_part lin3xs9_lift lin3ex4_kid lin3xu9_test lin3xu9_reg lin3xu5_kid lin3xu6_kid lin3xu6_branch lin3xu6_stop lin3xs8_kstop lin3xs8_kfirst lin3xs8_band lin3xp0_stop lin3xm8_stop lin3x05_shape lin3x05_guard lin3x05_child lin3x92_cap lin3w13_rootg lin3w41_band lin3e41_tow lin3e9_unit lin3w48_c_w41_level lin3w37_stop lin3ex4_ostop lin3e27_geo lin3i20_start lin3e318_ratio lin3i08_join lin3e653_find lin3e696_law lin3e695_law lin3e696_last lin3e670_initial lin3e227_upper lin3e573_order lin3e504_hist lin3e659_bound lin3e259_index lin3f18_sweep lin3e671_law lin3e787_stop lin3e699_guard lin3e699_pin lin3e83_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3y03_num lin3xv1_cover lin3xv1_kid.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xv1_kidm (stage lin3xv1): THE CHILD'S STOP COVER WITH lin3xu1_kid.StopM AS THE GOOD CASE.  StopM n hh cb = one stop with a law for each of the three kinds of root: free (KidStop), occupied (KidStopO), First (StopAny, no seed gap asked).
   So the coupling K4 (First root without the seed gap; work/integration/PLAN.md, ORTHOGONALITY) is not a premise any more.  What stays of it is KID_toll: 75/11 < R <= 160 with marker 0 gone, a First root without the gap, and the value at marker 0 under the toll.
   KID_mark of lin3xv1_kid is empty: under R = 14.9999 the value at marker 0 is over the toll, hence over AP.  kidLeft = the root is none of the three kinds; it is a condition on the root alone (left_shape).
   Not a statement that the machine never halts. *)
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation chooseStop := lin3e787_stop.chooseStop.
Local Notation StopM := lin3xu1_kid.StopM.
Local Notation rootFirst k := (lin3e695_law.rootFirst k (rootDate k)).
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Opaque lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e699_pin.measured lin3e83_law.pK lin3e35_kap.PK lin3e223_place.upperP.
(* the toll test of the First root's lifted stop, in the integers it reads (R <= 14.99994) *)
Definition tollOK (k:nat) : Prop := (lin3e27_geo.lam2*lin3e27_geo.lam2*2^37*2^pK k<=3*lin3i20_start.cL20*4096*measured k (lastTurn k))%Z.
Definition KID_toll (k:nat) : Prop := lin3xs8_band.fullFour k (lastTurn k) /\ markS k=0 /\ ~tollOK k /\ rootFirst k /\ ~lin3f18_sweep.seedGap k.
Lemma ap_toll k : 7<=k -> (AP (upperP k)<tollL (upperP k))%Z.
Proof. intro K. exact (proj1 (proj2 (proj2 (lin3e318_ratio.toll_ratio _ (lin3w13_rootg.reg_row k K))))). Qed.
(* marker 0 there means its value is at most AP *)
Lemma mark_value k : 0<markS k -> (lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k)) 0<=AP (upperP k))%Z.
Proof.
 intro M. unfold markS,lin3e659_bound.wideMarker in M. rewrite <-(lin3i08_join.root_scale k).
 match type of M with 0<lin3e653_find.boundary_at ?ok ?m => pose proof (proj2 (proj2 (lin3e653_find.boundary_spec ok m)) 0 M) as H end.
 cbv beta in H. apply Z.leb_le in H. exact H.
Qed.
Lemma toll_unmarked k : 7<=k -> (64<=pK k)%Z -> tollOK k -> markS k=0.
Proof.
 intros K P T. destruct (Nat.eq_dec (markS k) 0) as [E|E];[exact E|exfalso]. pose proof (mark_value k ltac:(clear - E;lia)) as V.
 pose proof (lin3x92_cap.toll_zero k K P T) as U. pose proof (ap_toll k K) as A. clear - V U A. lia.
Qed.
Lemma toll_low k : (2^pK k<=9*(1021*256*1021*measured k (lastTurn k)))%Z -> tollOK k.
Proof.
 intro H. unfold tollOK. set (y:=measured k (lastTurn k)) in *. set (a:=(2^pK k)%Z) in *.
 assert (Y:(0<=y)%Z) by (pose proof (pow_pos k) as P;fold a in P;clear - H P;lia).
 assert (N:(lin3e27_geo.lam2*lin3e27_geo.lam2*2^37*(9*(1021*256*1021))<=3*lin3i20_start.cL20*4096)%Z) by (vm_compute;discriminate).
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|exact H]|].
 replace (lin3e27_geo.lam2*lin3e27_geo.lam2*2^37*(9*(1021*256*1021*y)))%Z with (lin3e27_geo.lam2*lin3e27_geo.lam2*2^37*(9*(1021*256*1021))*y)%Z by ring.
 apply Z.mul_le_mono_nonneg_r;[exact Y|exact N].
Qed.
Theorem mark_empty k : 7<=k -> (64<=pK k)%Z -> ~KID_mark k.
Proof. intros K P ((_ & R) & M). rewrite (toll_unmarked k K P (toll_low k R)) in M. exact (Nat.lt_irrefl 0 M). Qed.
Section Kid.
Variables n z:nat.
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Hypotheses (Ek:k=z+7) (K4:k mod 4=0) (Pk:(64<=pK k)%Z).
Lemma K7m : 7<=k. Proof. clear - Ek. lia. Qed.
(* any stop kind of the old table with a plain law on all three roots *)
Lemma plain_m s : lin3ex4_kid.stopK s=true -> lin3xs9_kid.stopF s=true -> s<>Lift -> stopP k s ->
 (rootDate k mod 2=1 -> (contact k<=AP (lin3e41_tow.dP (lowD k 3)))%Z -> lin3x05_child.occGap k -> lin3xs4_kid.KidStopO n (hhOf s q) (cbOf s (PK k))) -> StopM n (hhOf s q) (cbOf s (PK k)).
Proof.
 intros Sk Sf NL SP O. split;[|split;[exact O|]].
 - intros RC Sg. exact (lin3xs4_kid.stop_plain n z s Ek K4 Pk Sk SP (fun E=>False_ind _ (NL E)) RC Sg).
 - intro Fi. exact (lin3xs9_kid.stop_first n z s (Z.of_nat q) Ek K4 Pk Sf SP eq_refl (fun E=>False_ind _ (NL E)) (lin3xv1_margin.root_margin4 k K7m) (lin3x05_shape.root_big n z Ek) Fi).
Qed.
Lemma one_m : chooseStop k q=lin3e787_stop.CrossOne -> StopM n (18+4*q) (PK k+4).
Proof.
 intro St. split;[|split].
 - intros RC Sg. exact (lin3xu5_kid.kid_one n z Ek K4 Pk St RC Sg).
 - intros Od Ca Og. exact (lin3xu5_kid.kid_one_occ n z Ek K4 Pk St Od Ca Og).
 - intro Fi. split;[exact (lin3xs4_kid.sizes_of n One K7m)|]. destruct (lin3xu5_kid.kid_one_first n z Ek K4 Pk St Fi) as (Law & Stop). eexists. split;[exact Law|exact (lin3xs9_part.stop_of_T n _ _ _ Stop)].
Qed.
Lemma two_m : lin3xm8_stop.twoLeanP k -> StopM n (hhOf Two q) (cbOf Two (PK k)).
Proof.
 intro T. split;[|split].
 - intros RC Sg. exact (lin3xu6_branch.kid_two_all n z Ek K4 Pk T RC Sg).
 - intros Od Ca Og. exact (lin3xu6_branch.kid_two_allO n z Ek K4 Pk T Od Ca Og).
 - intro Fi. destruct T as (St & Hi). destruct (Z_lt_le_dec (15*1021*measured k q) (4*2^pK k)) as [Lo|Lo].
   + split;[exact (lin3xs4_kid.sizes_of n Two K7m)|]. destruct (lin3xu6_kid.kid_two_first n z Ek K4 Pk (conj St (conj Lo Hi)) Fi) as (Law & Stop). eexists. split;[exact Law|exact (lin3xs9_part.stop_of_T n _ _ _ Stop)].
   + exact (lin3xs9_kid.stop_first n z Two (Z.of_nat q) Ek K4 Pk eq_refl (conj St (or_intror Lo)) eq_refl ltac:(discriminate) (lin3xv1_margin.root_margin4 k K7m) (lin3x05_shape.root_big n z Ek) Fi).
Qed.
Lemma four_m : lin3xu6_stop.fourLeanP k -> StopM n (hhOf Four q) (cbOf Four (PK k)).
Proof.
 intro T. split;[|split].
 - intros RC Sg. exact (lin3xu6_branch.kid_four_all n z Ek K4 Pk T RC Sg).
 - intros Od Ca Og. exact (lin3xu6_branch.kid_four_allO n z Ek K4 Pk T Od Ca Og).
 - intro Fi. destruct T as (St & Hi). destruct (Z_lt_le_dec (15*256*1021*1021*measured k q) (4*2^pK k)) as [Lo|Lo].
   + split;[exact (lin3xs4_kid.sizes_of n Four K7m)|]. destruct (lin3xu6_kid.kid_four_first n z Ek K4 Pk (conj St (conj Lo Hi)) Fi) as (Law & Stop). eexists. split;[exact Law|exact (lin3xs9_part.stop_of_T n _ _ _ Stop)].
   + exact (lin3xs9_kid.stop_first n z Four (Z.of_nat q) Ek K4 Pk eq_refl (conj St (or_intror (lin3xu6_branch.four_low _ _ Lo))) eq_refl ltac:(discriminate) (lin3xv1_margin.root_margin4 k K7m) (lin3x05_shape.root_big n z Ek) Fi).
Qed.
Lemma drop_m : lin3xu9_reg.dropTwo k q -> StopM n (hhOf Three q) (cbOf Three (PK k)).
Proof. intro B. split;[exact (lin3xu9_test.drop_free n z Ek K4 Pk B)|]. split;[exact (lin3xu9_test.drop_occ n z Ek K4 Pk B)|exact (lin3xu9_test.drop_first n z Ek K4 Pk B)]. Qed.
(* MergeFour, 75/11 < R <= 160 *)
Lemma full_m : lin3xs8_band.fullFour k q -> StopM n (18+4*q) (PK k+4) \/ KID_toll k.
Proof.
 intro W. pose proof K7m as K. pose proof (lin3xv1_date.root_before_stop k K) as Cq. pose proof (lin3x05_shape.root_big n z Ek) as Big.
 destruct (lin3w48_c_w41_level.lift_sides n z Ek) as (Rm & U4). pose proof (lin3xs4_kid.sizes_of n Lift K) as Sz.
 destruct (Nat.eq_dec (markS k) 0) as [M|M].
 - destruct (mark_split k ltac:(clear - Cq;lia)) as [J|J];[rewrite M in J;destruct (Nat.lt_irrefl 0 J)|].
   assert (F:lin3e696_law.rootCase k (rootDate k) -> lin3f18_sweep.seedGap k -> lin3xs4_kid.KidStop n (18+4*q) (PK k+4)).
   { intros RC Sg. split;[exact Sz|]. exists (lin3w37_stop.wideTail n). split;[exact (lin3xs8_kstop.full_kid_site n z Ek K4 W Rm Cq)|exact (lin3xs8_kstop.full_kid_stop n z Ek K4 Pk W J Rm U4 Cq Big RC Sg)]. }
   assert (O:rootDate k mod 2=1 -> (contact k<=AP (lin3e41_tow.dP (lowD k 3)))%Z -> lin3x05_child.occGap k -> lin3xs4_kid.KidStopO n (18+4*q) (PK k+4)).
   { intros Od Ca Og. split;[exact Sz|]. exists (lin3ex4_ostop.occTail n). split;[exact (lin3xs8_kstop.full_occ_site n z Ek K4 W Rm Cq)|exact (lin3xs8_kstop.full_occ_stop n z Ek K4 Pk W J Rm U4 Cq Big Od Ca Og)]. }
   destruct (le_dec_Z (lin3e27_geo.lam2*lin3e27_geo.lam2*2^37*2^pK k) (3*lin3i20_start.cL20*4096*measured k q)) as [T|T].
   + left. split;[exact F|]. split;[exact O|]. intro Fi. split;[exact Sz|]. exists (lin3w37_stop.wideTail n). split;[exact (lin3xs8_kstop.full_kid_site n z Ek K4 W Rm Cq)|exact (lin3xs8_kfirst.full_stop_any n z Ek K4 Pk W T Rm U4 Cq Big Fi)].
   + destruct (first_dec k (rootDate k)) as [Fi|Fi];[|left;split;[exact F|split;[exact O|intro H;destruct (Fi H)]]].
     destruct (le_dec (lin3e659_bound.wideMarker (lowD k 3) (lin3e504_hist.due k 0) (rootDate k)+2) (lin3e259_index.markerAt 2 (rootDate k))) as [G|G].
     * left. split;[exact F|]. split;[exact O|]. intros _. destruct (F (or_introl Fi) (fun _=>G)) as (S & TD & Law & Stop).
       split;[exact S|]. exists TD. split;[exact Law|exact (lin3xs9_part.stop_of_gap n TD _ _ Fi Stop)].
     * right. split;[exact W|]. split;[exact M|]. split;[exact T|]. split;[exact Fi|]. intro H. exact (G (H Fi)).
 - assert (J:0<markS k) by (clear - M;lia).
   destruct (Z_lt_le_dec (9*(1021*256*1021*measured k q)) (2^pK k)) as [L|L];[|destruct (mark_empty k K Pk (conj (conj (proj1 W) L) J))].
   assert (Lf:stopP k Lift) by (exact (conj L (proj2 W))). left. split;[|split].
   + intros RC Sg. exact (lin3xs4_kid.stop_plain n z Lift Ek K4 Pk eq_refl Lf (fun _=>J) RC Sg).
   + intros Od Ca Og. exact (lin3xs4_kid.ostop_lift n z Lift Ek K4 Pk eq_refl Lf (fun _=>J) Cq Od Ca Og).
   + intro Fi. split;[exact Sz|]. exists (lin3w37_stop.wideTail n). split;[exact (lin3xs8_kstop.full_kid_site n z Ek K4 W Rm Cq)|exact (lin3xs9_lift.lift_stop_any n z Ek K4 Lf Rm U4 J Fi)].
Qed.
(* THE CHILD'S STOP: a law for every kind of root, or a gap *)
Theorem kid_cover_m : (exists hh cb,StopM n hh cb) \/ KID_two k \/ GAP_four k \/ KID_merge_four k \/ KID_toll k.
Proof.
 pose proof K7m as K.
 assert (H:((exists hh cb,StopM n hh cb) \/ KID_toll k) \/ KID_two k \/ GAP_four k \/ KID_merge_four k \/ KID_mark k).
 { apply (stop_split k _ K).
   - intro S. left. do 2 eexists. exact (one_m S).
   - intro S. left. do 2 eexists. exact (two_m S).
   - intro S. left. do 2 eexists. exact (plain_m Full eq_refl eq_refl ltac:(discriminate) S (lin3xs4_kid.ostop_plain n z Full Ek K4 Pk eq_refl S)).
   - intro S. left. do 2 eexists. exact (drop_m S).
   - intro S. left. do 2 eexists. exact (plain_m Three eq_refl eq_refl ltac:(discriminate) S (lin3xs4_kid.ostop_plain n z Three Ek K4 Pk eq_refl S)).
   - intro S. left. do 2 eexists. exact (lin3xu1_kid.stop_strip n z Ek K4 Pk S).
   - intro S. left. do 2 eexists. exact (four_m S).
   - intro S. left. destruct (full_m S) as [F|F];[left;do 2 eexists;exact F|right;exact F]. }
 destruct H as [[H|H]|[H|[H|[H|H]]]];[tauto|tauto|tauto|tauto|tauto|destruct (mark_empty k K Pk H)].
Qed.
End Kid.
(* THE ROOT'S SIDE: a root with none of the three premises.  It does not mention the stop. *)
Definition kidLeft (k:nat) : Prop := ~rootFirst k /\ ~kidFree k /\ ~kidOcc k.
Theorem root_kinds k : rootFirst k \/ kidFree k \/ kidOcc k \/ kidLeft k.
Proof. unfold kidLeft. destruct (first_dec k (rootDate k)),(free_dec k),(occ_dec k);tauto. Qed.
(* K6 = contact strictly between AP (4 X) and the toll; the rest is an odd root date whose occupied gap fails *)
Theorem left_shape k : kidLeft k <-> ~rootFirst k /\ (contact k<tollL (upperP k))%Z /\
 ((AP (upperP k)<contact k)%Z \/ (rootDate k mod 2=1 /\ (contact k<=AP (upperP k))%Z /\ ~lin3x05_child.occGap k)).
Proof.
 unfold kidLeft,kidFree,kidOcc,lin3e696_law.rootCase,lin3e696_last.rootFull,lin3e670_initial.rootEmpty,lin3f18_sweep.seedGap. cbv zeta. rewrite !(lin3i08_join.root_scale k).
 change (lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) (rootDate k) (lin3e259_index.markerAt 2 (rootDate k))) with (contact k).
 destruct (Z_lt_le_dec (contact k) (tollL (upperP k))) as [A|A];[|split;[intros (F & G & _);exfalso;apply G;split;[tauto|intro;contradiction]|intros (_ & B & _);exfalso;lia]].
 assert (NA:~(tollL (upperP k)<=contact k)%Z) by lia.
 assert (Md:rootDate k mod 2=0 \/ rootDate k mod 2=1) by (pose proof (Nat.mod_upper_bound (rootDate k) 2);lia).
 destruct (Z_lt_le_dec (AP (upperP k)) (contact k)) as [B|B].
 - assert (NB:~(contact k<=AP (upperP k))%Z) by lia. tauto.
 - assert (NB:~(AP (upperP k)<contact k)%Z) by lia. destruct Md as [M|M].
   + assert (N1:rootDate k mod 2<>1) by lia. tauto.
   + assert (N0:rootDate k mod 2<>0) by lia. tauto.
Qed.
(* it is what is left of kidCoupled: the First roots without the gap are gone from it *)
Theorem coupled_split k : kidCoupled k <-> kidLeft k \/ (rootFirst k /\ ~lin3f18_sweep.seedGap k /\ ~kidOcc k).
Proof.
 unfold kidCoupled,kidLeft. split.
 - intros (F & O). destruct (first_dec k (rootDate k)) as [R|R];[right|left;tauto]. split;[exact R|]. split;[intro G;apply F;exact (conj (or_introl R) G)|exact O].
 - intros [H|(R & G & O)];[tauto|]. split;[intros (_ & S);exact (G S)|exact O].
Qed.

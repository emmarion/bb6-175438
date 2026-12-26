(* lin3ya8_z_xv1_kidm: lin3xv1_kidm over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3y03_kid.
From L3 Require lin3xv1_date lin3xv1_margin lin3ya8_z_xu1_kid lin3xs4_kid lin3ya8_z_xs4_kid lin3xs9_kid lin3ya8_z_xs9_kid lin3ya8_z_xs9_part lin3ya8_z_xs9_lift lin3ex4_kid lin3ya8_z_xu9_test lin3xu9_reg lin3ya8_z_xu5_kid lin3ya8_z_xu6_kid lin3xu6_branch lin3ya8_z_xu6_branch lin3xu6_stop lin3xs8_kstop lin3ya8_z_xs8_kstop lin3ya8_z_xs8_kfirst lin3xs8_band lin3xm8_stop lin3x05_shape lin3x05_guard lin3x05_child lin3e41_tow lin3e9_unit lin3w48_c_w41_level lin3w37_stop lin3ex4_ostop lin3e27_geo lin3i20_start lin3e696_law lin3e695_law lin3e227_upper lin3e504_hist lin3e659_bound lin3e259_index lin3f18_sweep lin3e671_law lin3e787_stop lin3e699_guard lin3e699_pin lin3e83_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3y03_num lin3ya0_z_y03_num lin3xv1_cover lin3ya8_z_xv1_cover lin3xv1_kid.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xv1_kidm.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation chooseStop := lin3e787_stop.chooseStop.
Local Notation StopM := lin3ya8_z_xu1_kid.StopM.
Local Notation rootFirst k := (lin3e695_law.rootFirst k (rootDate k)).
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Opaque lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e699_pin.measured lin3e83_law.pK lin3e35_kap.PK lin3e223_place.upperP.
Section Kid.
Variables n z:nat.
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Hypotheses (Ek:k=z+7) (K4:k mod 4=0) (Pk:(64<=pK k)%Z).
Lemma K7m : 7<=k. Proof. clear - Ek. lia. Qed.
Lemma plain_m s : lin3ex4_kid.stopK s=true -> lin3xs9_kid.stopF s=true -> s<>Lift -> stopP k s ->
 (rootDate k mod 2=1 -> (contact k<=AP (lin3e41_tow.dP (lowD k 3)))%Z -> lin3x05_child.occGap k -> lin3ya8_z_xs4_kid.KidStopO n (hhOf s q) (cbOf s (PK k))) -> StopM n (hhOf s q) (cbOf s (PK k)).
Proof.
 intros Sk Sf NL SP O. split;[|split;[exact O|]].
 - intros RC Sg. exact (lin3ya8_z_xs4_kid.stop_plain n z s Ek K4 Pk Sk SP (fun E=>False_ind _ (NL E)) RC Sg).
 - intro Fi. exact (lin3ya8_z_xs9_kid.stop_first n z s (Z.of_nat q) Ek K4 Pk Sf SP eq_refl (fun E=>False_ind _ (NL E)) (lin3xv1_margin.root_margin4 k K7m) (lin3x05_shape.root_big n z Ek) Fi).
Qed.
Lemma one_m : chooseStop k q=lin3e787_stop.CrossOne -> StopM n (18+4*q) (PK k+4).
Proof.
 intro St. split;[|split].
 - intros RC Sg. exact (lin3ya8_z_xu5_kid.kid_one n z Ek K4 Pk St RC Sg).
 - intros Od Ca Og. exact (lin3ya8_z_xu5_kid.kid_one_occ n z Ek K4 Pk St Od Ca Og).
 - intro Fi. split;[exact (lin3xs4_kid.sizes_of n One K7m)|]. destruct (lin3ya8_z_xu5_kid.kid_one_first n z Ek K4 Pk St Fi) as (Law & Stop). eexists. split;[exact Law|exact (lin3ya8_z_xs9_part.stop_of_T n _ _ _ Stop)].
Qed.
Lemma two_m : lin3xm8_stop.twoLeanP k -> StopM n (hhOf Two q) (cbOf Two (PK k)).
Proof.
 intro T. split;[|split].
 - intros RC Sg. exact (lin3ya8_z_xu6_branch.kid_two_all n z Ek K4 Pk T RC Sg).
 - intros Od Ca Og. exact (lin3ya8_z_xu6_branch.kid_two_allO n z Ek K4 Pk T Od Ca Og).
 - intro Fi. destruct T as (St & Hi). destruct (Z_lt_le_dec (15*1021*measured k q) (4*2^pK k)) as [Lo|Lo].
   + split;[exact (lin3xs4_kid.sizes_of n Two K7m)|]. destruct (lin3ya8_z_xu6_kid.kid_two_first n z Ek K4 Pk (conj St (conj Lo Hi)) Fi) as (Law & Stop). eexists. split;[exact Law|exact (lin3ya8_z_xs9_part.stop_of_T n _ _ _ Stop)].
   + exact (lin3ya8_z_xs9_kid.stop_first n z Two (Z.of_nat q) Ek K4 Pk eq_refl (conj St (or_intror Lo)) eq_refl ltac:(discriminate) (lin3xv1_margin.root_margin4 k K7m) (lin3x05_shape.root_big n z Ek) Fi).
Qed.
Lemma four_m : lin3xu6_stop.fourLeanP k -> StopM n (hhOf Four q) (cbOf Four (PK k)).
Proof.
 intro T. split;[|split].
 - intros RC Sg. exact (lin3ya8_z_xu6_branch.kid_four_all n z Ek K4 Pk T RC Sg).
 - intros Od Ca Og. exact (lin3ya8_z_xu6_branch.kid_four_allO n z Ek K4 Pk T Od Ca Og).
 - intro Fi. destruct T as (St & Hi). destruct (Z_lt_le_dec (15*256*1021*1021*measured k q) (4*2^pK k)) as [Lo|Lo].
   + split;[exact (lin3xs4_kid.sizes_of n Four K7m)|]. destruct (lin3ya8_z_xu6_kid.kid_four_first n z Ek K4 Pk (conj St (conj Lo Hi)) Fi) as (Law & Stop). eexists. split;[exact Law|exact (lin3ya8_z_xs9_part.stop_of_T n _ _ _ Stop)].
   + exact (lin3ya8_z_xs9_kid.stop_first n z Four (Z.of_nat q) Ek K4 Pk eq_refl (conj St (or_intror (lin3xu6_branch.four_low _ _ Lo))) eq_refl ltac:(discriminate) (lin3xv1_margin.root_margin4 k K7m) (lin3x05_shape.root_big n z Ek) Fi).
Qed.
Lemma drop_m : lin3xu9_reg.dropTwo k q -> StopM n (hhOf Three q) (cbOf Three (PK k)).
Proof. intro B. split;[exact (lin3ya8_z_xu9_test.drop_free n z Ek K4 Pk B)|]. split;[exact (lin3ya8_z_xu9_test.drop_occ n z Ek K4 Pk B)|exact (lin3ya8_z_xu9_test.drop_first n z Ek K4 Pk B)]. Qed.
Lemma full_m : lin3xs8_band.fullFour k q -> StopM n (18+4*q) (PK k+4) \/ KID_toll k.
Proof.
 intro W. pose proof K7m as K. pose proof (lin3xv1_date.root_before_stop k K) as Cq. pose proof (lin3x05_shape.root_big n z Ek) as Big.
 destruct (lin3w48_c_w41_level.lift_sides n z Ek) as (Rm & U4). pose proof (lin3xs4_kid.sizes_of n Lift K) as Sz.
 destruct (Nat.eq_dec (markS k) 0) as [M|M].
 - destruct (mark_split k ltac:(clear - Cq;lia)) as [J|J];[rewrite M in J;destruct (Nat.lt_irrefl 0 J)|].
   assert (F:lin3e696_law.rootCase k (rootDate k) -> lin3f18_sweep.seedGap k -> lin3ya8_z_xs4_kid.KidStop n (18+4*q) (PK k+4)).
   { intros RC Sg. split;[exact Sz|]. exists (lin3w37_stop.wideTail n). split;[exact (lin3xs8_kstop.full_kid_site n z Ek K4 W Rm Cq)|exact (lin3ya8_z_xs8_kstop.full_kid_stop n z Ek K4 Pk W J Rm U4 Cq Big RC Sg)]. }
   assert (O:rootDate k mod 2=1 -> (contact k<=AP (lin3e41_tow.dP (lowD k 3)))%Z -> lin3x05_child.occGap k -> lin3ya8_z_xs4_kid.KidStopO n (18+4*q) (PK k+4)).
   { intros Od Ca Og. split;[exact Sz|]. exists (lin3ex4_ostop.occTail n). split;[exact (lin3xs8_kstop.full_occ_site n z Ek K4 W Rm Cq)|exact (lin3ya8_z_xs8_kstop.full_occ_stop n z Ek K4 Pk W J Rm U4 Cq Big Od Ca Og)]. }
   destruct (le_dec_Z (lin3e27_geo.lam2*lin3e27_geo.lam2*2^37*2^pK k) (3*lin3i20_start.cL20*4096*measured k q)) as [T|T].
   + left. split;[exact F|]. split;[exact O|]. intro Fi. split;[exact Sz|]. exists (lin3w37_stop.wideTail n). split;[exact (lin3xs8_kstop.full_kid_site n z Ek K4 W Rm Cq)|exact (lin3ya8_z_xs8_kfirst.full_stop_any n z Ek K4 Pk W T Rm U4 Cq Big Fi)].
   + destruct (first_dec k (rootDate k)) as [Fi|Fi];[|left;split;[exact F|split;[exact O|intro H;destruct (Fi H)]]].
     destruct (le_dec (lin3e659_bound.wideMarker (lowD k 3) (lin3e504_hist.due k 0) (rootDate k)+2) (lin3e259_index.markerAt 2 (rootDate k))) as [G|G].
     * left. split;[exact F|]. split;[exact O|]. intros _. destruct (F (or_introl Fi) (fun _=>G)) as (S & TD & Law & Stop).
       split;[exact S|]. exists TD. split;[exact Law|exact (lin3ya8_z_xs9_part.stop_of_gap n TD _ _ Fi Stop)].
     * right. split;[exact W|]. split;[exact M|]. split;[exact T|]. split;[exact Fi|]. intro H. exact (G (H Fi)).
 - assert (J:0<markS k) by (clear - M;lia).
   destruct (Z_lt_le_dec (9*(1021*256*1021*measured k q)) (2^pK k)) as [L|L];[|destruct (mark_empty k K Pk (conj (conj (proj1 W) L) J))].
   assert (Lf:stopP k Lift) by (exact (conj L (proj2 W))). left. split;[|split].
   + intros RC Sg. exact (lin3ya8_z_xs4_kid.stop_plain n z Lift Ek K4 Pk eq_refl Lf (fun _=>J) RC Sg).
   + intros Od Ca Og. exact (lin3ya8_z_xs4_kid.ostop_lift n z Lift Ek K4 Pk eq_refl Lf (fun _=>J) Cq Od Ca Og).
   + intro Fi. split;[exact Sz|]. exists (lin3w37_stop.wideTail n). split;[exact (lin3xs8_kstop.full_kid_site n z Ek K4 W Rm Cq)|exact (lin3ya8_z_xs9_lift.lift_stop_any n z Ek K4 Lf Rm U4 J Fi)].
Qed.
Theorem kid_cover_m : (exists hh cb,StopM n hh cb) \/ KID_two k \/ GAP_four k \/ KID_merge_four k \/ KID_toll k.
Proof.
 pose proof K7m as K.
 assert (H:((exists hh cb,StopM n hh cb) \/ KID_toll k) \/ KID_two k \/ GAP_four k \/ KID_merge_four k \/ KID_mark k).
 { apply (stop_split k _ K).
   - intro S. left. do 2 eexists. exact (one_m S).
   - intro S. left. do 2 eexists. exact (two_m S).
   - intro S. left. do 2 eexists. exact (plain_m Full eq_refl eq_refl ltac:(discriminate) S (lin3ya8_z_xs4_kid.ostop_plain n z Full Ek K4 Pk eq_refl S)).
   - intro S. left. do 2 eexists. exact (drop_m S).
   - intro S. left. do 2 eexists. exact (plain_m Three eq_refl eq_refl ltac:(discriminate) S (lin3ya8_z_xs4_kid.ostop_plain n z Three Ek K4 Pk eq_refl S)).
   - intro S. left. do 2 eexists. exact (lin3ya8_z_xu1_kid.stop_strip n z Ek K4 Pk S).
   - intro S. left. do 2 eexists. exact (four_m S).
   - intro S. left. destruct (full_m S) as [F|F];[left;do 2 eexists;exact F|right;exact F]. }
 destruct H as [[H|H]|[H|[H|[H|H]]]];[tauto|tauto|tauto|tauto|tauto|destruct (mark_empty k K Pk H)].
Qed.
End Kid.
End WidthS.

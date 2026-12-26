From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xv1_date lin3xv1_cover lin3xs4_kid lin3xu9_test lin3xu9_reg lin3xu5_kid lin3xu6_branch lin3xu6_stop lin3xt6_kid lin3xs8_kstop lin3xs8_band lin3xp0_stop lin3xm8_stop lin3x05_shape lin3x05_guard lin3x05_child lin3e41_tow lin3e9_unit lin3w48_c_w41_level lin3w37_stop lin3ex4_ostop lin3v04_band lin3v08_fold lin3w41_band lin3e696_law lin3e695_law lin3e696_last lin3e670_initial lin3e227_upper lin3e570_row lin3e573_order lin3e504_hist lin3e659_bound lin3e259_index lin3f18_sweep lin3e671_law lin3e787_stop lin3e699_guard lin3e699_bound lin3e699_pin lin3w02_s16gen lin3e83_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3y03_num lin3xv1_cover.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xv1_kid (stage lin3xv1): the stop coordinate on the CHILD (k mod 4 = 0).  Same quantities A = 2^pK k, y = measured k (lastTurn k) as on pinch and fold.
   A child's stop law is not a law of the stop coordinate alone: KidStop asks rootCase and the seed gap, KidStopO asks an odd root date, contact under AP and occGap.  Those are the COUPLED premises (C3), named here, not hidden:
   kid_cover gives, at every child level, a stop part \/ a gap of the stop coordinate \/ kidCoupled = the root gives neither set of premises.  Not a statement that the machine never halts. *)
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation chooseStop := lin3e787_stop.chooseStop.
Local Notation KidStop := lin3xs4_kid.KidStop.
Local Notation KidStopO := lin3xs4_kid.KidStopO.
Local Opaque lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e699_pin.measured lin3e83_law.pK lin3e35_kap.PK lin3e223_place.upperP.
Section Gaps.
Variable k : nat.
Local Notation A := (2^pK k)%Z.
Local Notation x := (1021*measured k (lastTurn k))%Z.
Local Notation w := (1021*256*1021*measured k (lastTurn k))%Z.
Definition KID_two : Prop := (60*x<13*A /\ 4091*A<19208*x)%Z.             (* CrossTwo, 60/13 < R < 19208/4091 (no late law on the child) *)
Definition KID_merge_four : Prop := (5*w<A /\ 11*A<=75*w)%Z.              (* MergeFour, 5 < R <= 75/11 *)
Definition KID_mark : Prop := (75*w<11*A /\ A<=9*w)%Z /\ 0<markS k.       (* MergeFour, 75/11 < R <= 9 with marker 0 still there one turn later: the only child law there asks the marker gone *)
Definition kidFree : Prop := lin3e696_law.rootCase k (rootDate k) /\ lin3f18_sweep.seedGap k.
Definition kidOcc : Prop := rootDate k mod 2=1 /\ (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lowD k 3)))%Z /\ lin3x05_child.occGap k.
Definition kidCoupled : Prop := ~kidFree /\ ~kidOcc.
End Gaps.
Lemma pk_nonneg k : (0<=pK k)%Z.
Proof. Local Transparent lin3e83_law.pK. unfold lin3e83_law.pK. lia. Qed.
Local Opaque lin3e83_law.pK.
(* the case split alone, for any conclusion G: trichotomy at every edge of chooseStop and of the laws *)
Lemma stop_split k (G:Prop) : 7<=k ->
 let q:=lastTurn k in let a:=(2^pK k)%Z in let x:=(1021*measured k q)%Z in let w:=(1021*256*1021*measured k q)%Z in
 (chooseStop k q=lin3e787_stop.CrossOne -> G) ->
 (lin3xm8_stop.twoLeanP k -> G) ->
 (stopP k Full -> G) -> (lin3xu9_reg.dropTwo k q -> G) ->
 (stopP k Three -> G) -> (lin3xp0_stop.threeWideP k -> G) -> (lin3xu6_stop.fourLeanP k -> G) -> (lin3xs8_band.fullFour k q -> G \/ KID_mark k) ->
 G \/ KID_two k \/ GAP_four k \/ KID_merge_four k \/ KID_mark k.
Proof.
 intros K q a x w C1 C2 M2f M2w C3 C3w C4 M4.
 destruct (lin3e699_bound.turn_spec k K) as (_ & Top & _). fold q in Top. unfold lin3e699_guard.turnsOK in Top. apply Z.ltb_ge in Top. rewrite lin3w02_s16gen.charge_measured in Top. fold a in Top.
 pose proof (pow_pos k) as A0. fold a in A0.
 assert (Ch:exists m,chooseStop k q=m) by (eexists;reflexivity). destruct Ch as (m & Ch). pose proof Ch as Def.
 unfold lin3e787_stop.chooseStop in Def. cbv zeta in Def. fold a in Def.
 destruct (Z.leb_spec a (5*measured k q)) as [E1|E1];[left;apply C1;rewrite Ch,<-Def;reflexivity|].
 destruct (Z.leb_spec a (5*1021*measured k q)) as [E2|E2].
 { rewrite <-Def in Ch. destruct (Z_lt_le_dec (60*x) (13*a)) as [H|H].
   - destruct (Z_lt_le_dec (4091*a) (19208*x)) as [L|L];[right;left;exact (conj H L)|left;apply M2w;split;[exact L|]]. fold q a. unfold x in *. clear - E2 A0. lia.
   - left. apply C2. split;[exact Ch|]. fold q a. unfold x in H. clear - H. lia. }
 destruct (Z.leb_spec a (160*1021*measured k q)) as [E3|E3].
 { assert (H3:(a<=160*(1021*measured k q))%Z) by (clear - E3;lia). assert (H:(19208*(1021*measured k q)<=4091*a)%Z) by (clear - E2 A0;lia).
   destruct (lin3xu9_reg.full_or_drop k q (pk_nonneg k) H3 H) as [F|F];[left;apply M2f|left;exact (M2w F)].
   split;[exact F|]. fold q a. clear - E1. exact E1. }
 destruct (Z.leb_spec a (5*256*1021*measured k q)) as [E4|E4].
 { rewrite <-Def in Ch. left. destruct (Z_lt_le_dec (15*256*1021*measured k q) (4*a)) as [H|H];[exact (C3w (conj Ch H))|exact (C3 (conj Ch (or_intror H)))]. }
 destruct (Z.leb_spec a (5*1021*256*1021*measured k q)) as [E5|E5].
 { rewrite <-Def in Ch. destruct (Z_lt_le_dec (60*w) (13*a)) as [H|H];[right;right;left;split;[exact H|fold q a;unfold w;clear - E5;lia]|].
   left. apply C4. split;[exact Ch|]. fold q a. unfold w in H. clear - H. lia. }
 destruct (Z_lt_le_dec (75*w) (11*a)) as [H|H].
 - assert (F:lin3xs8_band.fullFour k q) by (split;[exact H|fold a;clear - Top;lia]). destruct (M4 F);tauto.
 - right;right;right;left. split;[fold q a;clear - E5;lia|exact H].
Qed.
Lemma first_dec k C : lin3e695_law.rootFirst k C \/ ~lin3e695_law.rootFirst k C.
Proof.
 unfold lin3e695_law.rootFirst. cbv zeta. set (a:=lin3e227_upper.tollL _). set (b:=lin3e570_row.rowPrice _ _ _). set (c:=lin3e9_unit.AP _).
 destruct (Z_le_gt_dec a b);[left;left;assumption|]. destruct (Nat.eq_dec (C mod 2) 1) as [E|E];[|right;intros [H|[H _]];[lia|contradiction]].
 destruct (Z_lt_le_dec c b);[left;right;split;assumption|right;intros [H|[_ H]];lia].
Qed.
Lemma le_dec_Z (a b:Z) : (a<=b)%Z \/ ~(a<=b)%Z.
Proof. destruct (Z_le_gt_dec a b);[left;assumption|right;lia]. Qed.
Lemma free_dec k : kidFree k \/ ~kidFree k.
Proof.
 unfold kidFree,lin3e696_law.rootCase,lin3e696_last.rootFull,lin3e670_initial.rootEmpty,lin3f18_sweep.seedGap. cbv zeta.
 destruct (first_dec k (rootDate k)) as [F|F].
 - destruct (le_dec (lin3e659_bound.wideMarker (lowD k 3) (lin3e504_hist.due k 0) (rootDate k)+2) (lin3e259_index.markerAt 2 (rootDate k)));tauto.
 - destruct (le_dec_Z (lin3e227_upper.tollL (lin3e41_tow.dP (lowD k 3))) (lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) (rootDate k) (lin3e259_index.markerAt 2 (rootDate k))));[tauto|].
   destruct (Nat.eq_dec (rootDate k mod 2) 0);[|tauto].
   destruct (le_dec_Z (lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) (rootDate k) (lin3e259_index.markerAt 2 (rootDate k))) (lin3e9_unit.AP (upperP k)));tauto.
Qed.
Lemma occ_dec k : kidOcc k \/ ~kidOcc k.
Proof.
 unfold kidOcc,lin3x05_child.occGap. cbv zeta. destruct (Nat.eq_dec (rootDate k mod 2) 1);[|tauto].
 destruct (le_dec_Z (lin3x05_guard.contact k) (lin3e9_unit.AP (lin3e41_tow.dP (lowD k 3))));[|tauto].
 destruct (le_dec (lin3e659_bound.wideMarker (lowD k 3) (lin3e504_hist.due k 0) (S (rootDate k))+2) (lin3e259_index.markerAt 2 (S (rootDate k))));tauto.
Qed.
Section Kid.
Variables n z:nat.
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Hypotheses (Ek:k=z+7) (K4:k mod 4=0) (Pk:(64<=pK k)%Z).
Lemma K7n : 7<=k. Proof. clear -Ek. lia. Qed.
Theorem kid_free_cover : kidFree k ->
 (exists hh cb,KidStop n hh cb) \/ KID_two k \/ GAP_four k \/ KID_merge_four k \/ KID_mark k.
Proof.
 intros (RC & Sg). pose proof K7n as K. pose proof (lin3xv1_date.root_before_stop k K) as Cq.
 apply (stop_split k _ K).
 - intro St. do 2 eexists. exact (lin3xu5_kid.kid_one n z Ek K4 Pk St RC Sg).
 - intro T. do 2 eexists. exact (lin3xu6_branch.kid_two_all n z Ek K4 Pk T RC Sg).
 - intro F. do 2 eexists. exact (lin3xs4_kid.stop_plain n z Full Ek K4 Pk eq_refl F ltac:(discriminate) RC Sg).
 - intro B. do 2 eexists. exact (lin3xu9_test.drop_free n z Ek K4 Pk B RC Sg).
 - intro T. do 2 eexists. exact (lin3xs4_kid.stop_plain n z Three Ek K4 Pk eq_refl T ltac:(discriminate) RC Sg).
 - intro T. exists (20+4*q),(3*PK k+8). split;[exact (lin3xs4_kid.sizes_of n Three K)|exact (lin3xt6_kid.kid_strip n z Ek K4 Pk T RC Sg)].
 - intro T. do 2 eexists. exact (lin3xu6_branch.kid_four_all n z Ek K4 Pk T RC Sg).
 - intro W. destruct (mark_split k ltac:(clear - Cq;lia)) as [J|J].
   + destruct (Z_lt_le_dec (9*(1021*256*1021*measured k q)) (2^pK k)) as [L|L];[left|right;exact (conj (conj (proj1 W) L) J)].
     do 2 eexists. exact (lin3xs4_kid.stop_plain n z Lift Ek K4 Pk eq_refl (conj L (proj2 W)) (fun _=>J) RC Sg).
   + left. destruct (lin3w48_c_w41_level.lift_sides n z Ek) as (Rm & U4). exists (18+4*q),(PK k+4). split;[exact (lin3xs4_kid.sizes_of n Lift K)|].
     exists (lin3w37_stop.wideTail n). split;[exact (lin3xs8_kstop.full_kid_site n z Ek K4 W Rm Cq)|exact (lin3xs8_kstop.full_kid_stop n z Ek K4 Pk W J Rm U4 Cq (lin3x05_shape.root_big n z Ek) RC Sg)].
Qed.
Theorem kid_occ_cover : kidOcc k ->
 (exists hh cb,KidStopO n hh cb) \/ KID_two k \/ GAP_four k \/ KID_merge_four k \/ KID_mark k.
Proof.
 intros (Od & Ca & Og). pose proof K7n as K. pose proof (lin3xv1_date.root_before_stop k K) as Cq.
 apply (stop_split k _ K).
 - intro St. do 2 eexists. exact (lin3xu5_kid.kid_one_occ n z Ek K4 Pk St Od Ca Og).
 - intro T. do 2 eexists. exact (lin3xu6_branch.kid_two_allO n z Ek K4 Pk T Od Ca Og).
 - intro F. do 2 eexists. exact (lin3xs4_kid.ostop_plain n z Full Ek K4 Pk eq_refl F Od Ca Og).
 - intro B. do 2 eexists. exact (lin3xu9_test.drop_occ n z Ek K4 Pk B Od Ca Og).
 - intro T. do 2 eexists. exact (lin3xs4_kid.ostop_plain n z Three Ek K4 Pk eq_refl T Od Ca Og).
 - intro T. exists (20+4*q),(3*PK k+8). split;[exact (lin3xs4_kid.sizes_of n Three K)|]. destruct (lin3xt6_kid.kid_strip_occ n z Ek K4 Pk T Od Ca Og) as (Law & Stop). exact (lin3xs4_kid.ostop_of_mode n _ _ _ Law Stop).
 - intro T. do 2 eexists. exact (lin3xu6_branch.kid_four_allO n z Ek K4 Pk T Od Ca Og).
 - intro W. destruct (mark_split k ltac:(clear - Cq;lia)) as [J|J].
   + destruct (Z_lt_le_dec (9*(1021*256*1021*measured k q)) (2^pK k)) as [L|L];[left|right;exact (conj (conj (proj1 W) L) J)].
     do 2 eexists. exact (lin3xs4_kid.ostop_lift n z Lift Ek K4 Pk eq_refl (conj L (proj2 W)) (fun _=>J) Cq Od Ca Og).
   + left. destruct (lin3w48_c_w41_level.lift_sides n z Ek) as (Rm & U4). exists (18+4*q),(PK k+4). split;[exact (lin3xs4_kid.sizes_of n Lift K)|].
     exists (lin3ex4_ostop.occTail n). split;[exact (lin3xs8_kstop.full_occ_site n z Ek K4 W Rm Cq)|exact (lin3xs8_kstop.full_occ_stop n z Ek K4 Pk W J Rm U4 Cq (lin3x05_shape.root_big n z Ek) Od Ca Og)].
Qed.
(* both kinds of root in one statement: C3 for the child's stop *)
Theorem kid_cover : (kidFree k /\ exists hh cb,KidStop n hh cb) \/ (kidOcc k /\ exists hh cb,KidStopO n hh cb) \/ kidCoupled k \/ KID_two k \/ GAP_four k \/ KID_merge_four k \/ KID_mark k.
Proof.
 destruct (free_dec k) as [F|F].
 - destruct (kid_free_cover F) as [H|H];[left;exact (conj F H)|right;right;right;exact H].
 - destruct (occ_dec k) as [O|O];[|right;right;left;exact (conj F O)].
   destruct (kid_occ_cover O) as [H|H];[right;left;exact (conj O H)|right;right;right;exact H].
Qed.
End Kid.

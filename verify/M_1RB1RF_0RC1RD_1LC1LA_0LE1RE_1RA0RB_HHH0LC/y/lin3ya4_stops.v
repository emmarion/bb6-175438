(* lin3ya4_stops, by hand (stage lin3ya4): THE CHILD'S STOPS AS INSTANCES of lin3ya4_prod.kidStopSound: one test and one lemma for each, free of root, row two and rows.
   oldS : the stops of lin3xs4 and lin3xt6 (kidStopM);  oneS : CrossOne on its whole band (lin3xu5);  leanS : CrossTwo and CrossFour lean (lin3xu6);
   dropS : MergeTwo with the shorter child, R 4.695 .. 6.818 (lin3xu9; contains lin3xu4's windows and lin3xt4's);  fullS : MergeFour full merge, R 75/11 .. 160 (lin3xs8).
   Only fullS looks at the root's kind: a First root needs the toll at the last marker (KID_toll, what is left of K4), every other root only the budget.
   No level, no step bound. *)
From BusyCoq Require BB62.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3w48_fast lin3e221_loop lin3e699_guard lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3ya0_z_y03_level.
From L3 Require lin3ya0_width lin3e695_law lin3v15_empty lin3xs4_reg lin3y03_kid lin3ya0_z_xp1_reg lin3ya0_z_xm8_reg lin3ya3_z_xs8_test lin3ya0_z_xf5_kid lin3ya0_z_x92_level lin3ya0_z_xp0_reg
 lin3ya8_z_xu1_kid lin3ya8_z_xs9_kid lin3ya8_z_xs4_kid lin3ya8_z_xu5_num lin3ya8_z_xu6_branch lin3ya8_z_xu6_kid lin3ya8_z_xu9_test lin3ya8_z_xs8_kpart lin3ex4_kid lin3ya8_z_xs9_part lin3xu6_branch lin3xm8_stop lin3xs4_kid lin3ya4_prop lin3ya4_prod.
Import lin3xs4_reg lin3ya4_prod.
Local Open Scope nat_scope.
Unset Lia Cache.
Local Notation rootDate := lin3e671_law.rootDate.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition oldS : kidStop := fun n0 fi s Q => lin3ya8_z_xu1_kid.kidStopM (level (S n0)) s Q.
Definition oneS : kidStop := fun n0 fi s Q => lin3ya0_z_xp1_reg.oneAnyT (level (S n0)) Q.
Definition leanS : kidStop := fun n0 fi s Q => lin3ya8_z_xu6_branch.leanCrossT (level (S n0)) Q.
Definition dropS : kidStop := fun n0 fi s Q => lin3ya8_z_xu9_test.dropK (level (S n0)) Q.
Definition fullS : kidStop := fun n0 fi s Q => let k:=level (S n0) in lin3ya3_z_xs8_test.fullT k Q &&& (if fi then lin3ya0_z_x92_level.tollT k Q else lin3ya0_z_xf5_kid.overT k Q).
Theorem old_sound : kidStopSound oldS.
Proof.
 intros n0 z r k Kz K4 Z1 Pk Cq Big s Q H.
 set (t:={| gS:=s;gR:=First;gW:=Paid;gQ:=Q;gC:=0%Z;gCut:=nil |}).
 destruct (proj2 (lin3ya8_z_xu1_kid.stop_any n0 z t Kz K4 H) Pk Cq Big) as (hh & cb & S). exists hh,cb. exact (lin3ya4_prop.stop_all _ _ _ _ S).
Qed.
Theorem one_sound : kidStopSound oneS.
Proof.
 intros n0 z r k Kz K4 Z1 Pk Cq Big s Q H. destruct (lin3ya8_z_xu5_num.kid_one_parts (S n0) z Q Kz K4 Pk H) as (_ & A & B & D). do 2 eexists. exact (lin3ya4_prop.stop_all _ _ _ _ (conj A (conj B D))).
Qed.
Theorem lean_sound : kidStopSound leanS.
Proof.
 intros n0 z r k Kz K4 Z1 Pk Cq Big s Q H. assert (K:7<=k) by (clear -Kz;lia). destruct (lin3ya8_z_xu6_branch.lean_cross_ok k Q K H) as (V & [P|P]).
 - exists (lin3y03_kid.hhOf Two (lastTurn k)),(lin3y03_kid.cbOf Two (lin3e35_kap.PK k)). apply lin3ya4_prop.stop_all. split;[exact (lin3ya8_z_xu6_branch.kid_two_all (S n0) z Kz K4 Pk P)|]. split;[exact (lin3ya8_z_xu6_branch.kid_two_allO (S n0) z Kz K4 Pk P)|].
   intro Fi. destruct P as (Stop & Hi). destruct (Z_lt_le_dec (15*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^lin3e83_law.pK k)) as [Lo|Lo].
   + destruct (lin3ya8_z_xu6_kid.kid_two_first (S n0) z Kz K4 Pk (conj Stop (conj Lo Hi)) Fi) as (Law & St). split;[exact (lin3xs4_kid.sizes_of (S n0) Two K)|]. eexists. split;[exact Law|exact (lin3ya8_z_xs9_part.stop_of_T (S n0) _ _ _ St)].
   + exact (lin3ya8_z_xs9_kid.stop_first (S n0) z Two Q Kz K4 Pk eq_refl (conj Stop (or_intror Lo)) V ltac:(discriminate) Cq Big Fi).
 - exists (lin3y03_kid.hhOf Four (lastTurn k)),(lin3y03_kid.cbOf Four (lin3e35_kap.PK k)). apply lin3ya4_prop.stop_all. split;[exact (lin3ya8_z_xu6_branch.kid_four_all (S n0) z Kz K4 Pk P)|]. split;[exact (lin3ya8_z_xu6_branch.kid_four_allO (S n0) z Kz K4 Pk P)|].
   intro Fi. destruct P as (Stop & Hi). destruct (Z_lt_le_dec (15*256*1021*1021*lin3e699_pin.measured k (lastTurn k)) (4*2^lin3e83_law.pK k)) as [Lo|Lo].
   + destruct (lin3ya8_z_xu6_kid.kid_four_first (S n0) z Kz K4 Pk (conj Stop (conj Lo Hi)) Fi) as (Law & St). split;[exact (lin3xs4_kid.sizes_of (S n0) Four K)|]. eexists. split;[exact Law|exact (lin3ya8_z_xs9_part.stop_of_T (S n0) _ _ _ St)].
   + exact (lin3ya8_z_xs9_kid.stop_first (S n0) z Four Q Kz K4 Pk eq_refl (conj Stop (or_intror (lin3xu6_branch.four_low _ _ Lo))) V ltac:(discriminate) Cq Big Fi).
Qed.
Theorem drop_sound : kidStopSound dropS.
Proof.
 intros n0 z r k Kz K4 Z1 Pk Cq Big s Q H. destruct (lin3ya8_z_xu9_test.drop_ok k Q ltac:(clear -Kz;lia) H) as (_ & B). do 2 eexists. apply lin3ya4_prop.stop_all.
 split;[exact (lin3ya8_z_xu9_test.drop_free (S n0) z Kz K4 Pk B)|]. split;[exact (lin3ya8_z_xu9_test.drop_occ (S n0) z Kz K4 Pk B)|exact (lin3ya8_z_xu9_test.drop_first (S n0) z Kz K4 Pk B)].
Qed.
Theorem full_sound : kidStopSound fullS.
Proof.
 intros n0 z r k Kz K4 Z1 Pk Cq Big s Q H. unfold fullS in H. cbv zeta in H. fold k in H. apply both in H. destruct H as (F & A). assert (Lt:rootDate k<lastTurn k) by (clear -Cq;lia).
 exists (lin3y03_kid.hhOf Lift (lastTurn k)),(lin3y03_kid.cbOf Lift (lin3e35_kap.PK k)). destruct r.
 - (* a First root: the toll gives the budget too *)
   assert (Ov:lin3ya0_z_xf5_kid.overT k Q=true) by (unfold lin3ya0_z_xf5_kid.overT;rewrite A;reflexivity).
   split;[exact (lin3ya8_z_xs8_kpart.kid_full_free (S n0) z Q Kz K4 Pk F Lt Big Ov)|]. split;[exact (lin3ya8_z_xs8_kpart.kid_full_occ (S n0) z Q Kz K4 Pk F Lt Big Ov)|].
   intros _ Fi. exact (lin3ya8_z_xs8_kpart.kid_full_first (S n0) z Q Kz K4 Pk F Lt Big A Fi).
 - split;[exact (lin3ya8_z_xs8_kpart.kid_full_free (S n0) z Q Kz K4 Pk F Lt Big A)|]. split;[exact (lin3ya8_z_xs8_kpart.kid_full_occ (S n0) z Q Kz K4 Pk F Lt Big A)|]. intro X. discriminate X.
Qed.
(* ALL the child's stops *)
Definition allS : kidStop := orK oldS (orK oneS (orK leanS (orK dropS fullS))).
Theorem all_sound : kidStopSound allS.
Proof. exact (orK_sound _ _ old_sound (orK_sound _ _ one_sound (orK_sound _ _ lean_sound (orK_sound _ _ drop_sound full_sound)))). Qed.
End WidthS.

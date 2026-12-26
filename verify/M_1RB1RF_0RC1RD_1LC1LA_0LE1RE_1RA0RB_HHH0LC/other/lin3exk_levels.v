(* lin3exk_levels (exploration): soundness of two tests in rounded arithmetic (width lin3exi_levels.w4, 1600 bits): spentT = root date odd, contact 4X .. 88/15 X; shortT = root date odd, 88/15 X .. 118/15 X. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia Bool.
From L3 Require lin3ex7_pow lin3exg_test lin3exg_class lin3exf_root lin3exi_levels lin3exk_law lin3exk_o2 lin3e671_law lin3e83_law lin3e223_place lin3x05_guard lin3exi_o2 lin3e774_residue.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate.
Notation gT := (@lin3exg_test.geX lin3exi_levels.w4).
Notation lT := (@lin3exg_test.leX lin3exi_levels.w4).
Notation mu := lin3exg_test.mu.
Definition dT k C := @lin3exg_test.dateX lin3exi_levels.w4 k C.
Definition spentT (k:nat) (C:Z) : bool := (dT k C && (gT k C mu 4 && lT k C (15*mu) 88))%bool.
Definition routeT (k:nat) (C:Z) : bool := (dT k C && lT k C (4*mu) 23)%bool.
Definition shortT (k:nat) (C:Z) : bool := (dT k C && (gT k C (15*mu) 88 && lT k C (15*mu) 118))%bool.
Lemma date_of k C : (7<=k)%nat -> 4<=C -> Z.even C=false -> dT k C=true ->
 Z.of_nat (lin3e671_law.rootDate k)=C /\ lin3exg_class.rwinx false (2^lin3e83_law.pK k) (lin3exf_root.XR k (C/2)) /\ 2<=C/2.
Proof.
 intros K C4 Ev Dt. pose proof (lin3exi_levels.date_snd _ k C K C4 Dt) as W. rewrite Ev in W.
 pose proof (lin3exf_root.half2 k C K C4) as H2. split;[|split;[exact W|exact H2]].
 rewrite (lin3exg_class.c_form k (C/2) false K ltac:(lia) W). pose proof (Z.div_mod C 2 ltac:(lia)) as D. rewrite Zmod_odd,<-Z.negb_even,Ev in D. cbn [negb] in D. lia.
Qed.
Lemma mu0 : 0<mu. Proof. reflexivity. Qed.
Theorem spent_level k C : (7<=k)%nat -> 4<=C -> Z.even C=false -> spentT k C=true ->
 Z.of_nat (lin3e671_law.rootDate k)=C /\ lin3exk_law.spent k.
Proof.
 intros K C4 Ev H. apply andb_prop in H. destruct H as (Dt & H). apply andb_prop in H. destruct H as (A & B).
 destruct (date_of k C K C4 Ev Dt) as (E & W & H2). split;[exact E|]. pose proof mu0.
 apply (lin3exg_test.ge_snd k C K C4) in A;[|lia|lia]. apply (lin3exg_test.le_snd k C K C4) in B;[|lia|lia].
 pose proof (lin3exi_o2.vpos k K) as V0.
 refine (lin3exk_o2.spent_of k (C/2) K ltac:(lia) W _ B).
 eapply Z.lt_le_trans;[|exact A]. apply Z.mul_lt_mono_pos_r;[exact V0|reflexivity].
Qed.
Theorem route_level k C : (7<=k)%nat -> 4<=C -> Z.even C=false -> routeT k C=true ->
 1024*lin3e774_residue.scale (lin3e223_place.upperP k)*lin3x05_guard.contact k+256*lin3e774_residue.scale (lin3e223_place.upperP k)+8<=5888*(lin3e774_residue.scale (lin3e223_place.upperP k)*lin3e774_residue.scale (lin3e223_place.upperP k)).
Proof.
 intros K C4 Ev H. apply andb_prop in H. destruct H as (Dt & B).
 destruct (date_of k C K C4 Ev Dt) as (_ & W & H2). pose proof mu0.
 apply (lin3exg_test.le_snd k C K C4) in B;[|lia|lia]. exact (lin3exk_o2.route_of k (C/2) K ltac:(lia) W B).
Qed.
Theorem short_level k C : (7<=k)%nat -> 4<=C -> Z.even C=false -> shortT k C=true ->
 Z.of_nat (lin3e671_law.rootDate k)=C /\ lin3exk_law.shorted k.
Proof.
 intros K C4 Ev H. apply andb_prop in H. destruct H as (Dt & H). apply andb_prop in H. destruct H as (A & B).
 destruct (date_of k C K C4 Ev Dt) as (E & W & H2). split;[exact E|]. pose proof mu0.
 pose proof (lin3exg_class.a_range k (C/2) false K ltac:(lia) W) as (_ & R).
 apply (lin3exg_test.ge_snd k C K C4) in A;[|lia|lia]. apply (lin3exg_test.le_snd k C K C4) in B;[|lia|lia].
 apply (lin3exg_test.strict k (C/2) (15*mu) 88 K ltac:(lia) ltac:(lia) ltac:(lia) R) in A.
 exact (proj2 (lin3exk_o2.shorted_iff k (C/2) K ltac:(lia) W) (conj A B)).
Qed.

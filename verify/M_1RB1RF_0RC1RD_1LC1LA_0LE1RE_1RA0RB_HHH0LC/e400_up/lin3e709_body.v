From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel lin3e111_int.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e35_kap lin3e35_hcr lin3e17_val lin3e707_token lin3e108_l1s lin3e707_train lin3e331_unit lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition core k o :=
 match o with
 | OFull _ => dtsN (PK k)
 | OLean p j t _ _ => fast_lean p j t ++ dtsN p
 end.
Definition lastG o := match o with OFull (g,_) | OLean _ _ _ g _=>g end.
Definition pending o := match o with OFull (_,gs) | OLean _ _ _ _ gs=>gs end.
Lemma six_series k p j h js :
 3<=k -> j<>KV -> Forall (fun i=>p+i<=PK k) js ->
 forall q s,64<=q -> snug k j h q 2 s ->
 exists d,vtrain s (map (fun i=>(6*LpF (p+i))%N) js)=Some d /\
 snug k j h (q+length js) 2 d.
Proof.
 intros K J A. induction A as [|i js I F IH];intros q s Q H.
 - cbn [length]. rewrite Nat.add_0_r. exists s. auto.
 - destruct (six_read k j h q s _ K Q J H I) as (a & E & B).
   cbn [length map vtrain]. rewrite E. replace (q+S (length js)) with (S q+length js) by lia.
   exact (IH (S q) _ ltac:(lia) B).
Qed.
Lemma inner_gap k p :
 P0K k<=p<PK k -> broad k (6*LpF p)%N.
Proof.
 intros (A & B). split;[|exact (proj2 (six_bound p (PK k) ltac:(lia)))].
 rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
 pose proof (pow4_L p) as D. rewrite <-p4_eq,p4S' in D.
 assert (G:(p4 (P0K k)<=p4 p)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
 lia.
Qed.
Lemma lean_read k p t j h q s :
 3<=k -> j<>KV -> 64<=q -> q+PK k+1<=ceiling k ->
 P0K k<=p<PK k -> broad k (t-2)%N -> snug k j h q 2 s ->
 exists d,vtrain s (fast_lean p (PK k-p-1) t++dtsN p)=Some d /\ snug k j h (q+PK k+1) 2 d.
Proof.
 intros K J Q C P W F.
 set (js:=rev (seq 1 (PK k-p-1))).
 assert (L:length js=PK k-p-1) by (unfold js;rewrite length_rev,length_seq;reflexivity).
 assert (I:Forall (fun i=>p+i<=PK k) js).
 { apply Forall_forall. unfold js. intros i A. rewrite <-in_rev in A. apply in_seq in A. lia. }
 destruct (six_series k p j h _ K J I q s Q F) as (a & E & B).
 destruct (broad_train k j h [(t-2)%N] _ K J ltac:(constructor;[exact W|constructor])
   (inner_gap k p P) (q+length js) 2 a ltac:(lia) ltac:(cbn [length];lia) B)
   as (b & R & D).
 rewrite six_res in D. cbn [length] in D.
 destruct (units_read k j h p K J ltac:(lia) (q+length js+1+1) b ltac:(lia) D) as (d & V & T).
 exists d. split.
 - unfold fast_lean. fold js. rewrite vtrain_app,vtrain_app,E.
   cbn [app] in R. rewrite R. exact V.
 - replace (q+PK k+1) with (q+length js+1+1+p) by lia. exact T.
Qed.

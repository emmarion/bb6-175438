From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e17_val lin3e35_hcr lin3e105_skel lin3e111_int lin3e525_tick lin3e707_cost lin3e707_train lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition credit P q b := margin 9 (p4 P) KE 1 q b.
Lemma high_first P q s :
 128<=P -> 64<=q<=limit P -> credit P q 3 s ->
 exists a,vmk s (sixGap P)=Some a /\ credit P (S q) 2 a.
Proof.
 intros L Q F.
 assert (G:ranged P (sixGap P)).
 { unfold sixGap. split;[|exact (proj2 (six_bound P P (le_n _)))].
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (big_price P L). lia. }
 destruct (scale_marker 9 P KE 1 q 3 s _ ltac:(lia) L Q ltac:(discriminate) F G)
   as (a & E & V).
 unfold sixGap in V. rewrite six_res in V. exists a. exact (conj E V).
Qed.
Lemma high_series P p js :
 128<=P -> Forall (fun i=>p+i<=P) js ->
 forall q s,64<=q -> q+length js<=limit P -> credit P q 2 s ->
 exists d,vtrain s (List.map (fun i=>(6*LpF (p+i))%N) js)=Some d /\
 credit P (q+length js) 2 d.
Proof.
 intros L A. induction A as [|i js I F IH];intros q s Q C H;cbn [length] in *.
 - rewrite Nat.add_0_r. exists s. auto.
 - destruct (six_bound _ _ I) as (Y & U).
   destruct (bank_marker 9 (p4 P) KE 1 q 2 s (6*LpF (p+i))%N ltac:(lia)
     (small_cost P q L ltac:(unfold limit in C;lia)) (big_price _ L) Q ltac:(discriminate) H
     (N2Z.is_nonneg _) U) as (a & E & B).
   rewrite six_res in B. cbn [List.map vtrain]. rewrite E.
   replace (q+S (length js)) with (S q+length js) by lia.
   exact (IH (S q) _ ltac:(lia) ltac:(lia) B).
Qed.
Lemma paid_train P q s :
 128<=P -> 64<=q -> q+P+1<=limit P -> credit P q 3 s ->
 exists d,vtrain s (sixGap P::dtsN P)=Some d /\ credit P (q+P+1) 2 d.
Proof.
 intros L Q U H. destruct (high_first P q s L ltac:(lia) H) as (a & E & D).
 cbn [vtrain]. rewrite E. replace (q+P+1) with (S q+P) by lia.
 exact (scale_six 9 P KE 1 P ltac:(lia) L ltac:(discriminate)
    (le_n _) (S q) a ltac:(lia) ltac:(lia) D).
Qed.

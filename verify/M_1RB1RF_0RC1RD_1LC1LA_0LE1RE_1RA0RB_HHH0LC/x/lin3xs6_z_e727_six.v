(* lin3xs6_z_e727_six: lin3e727_six WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3e727_six. *)
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e17_val lin3e35_hcr lin3e105_skel lin3e111_int lin3e525_tick lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e727_six.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition funding r f P q b := margin r (p4 P) (initialK f) (initialH f) q b.
Lemma start_six r f P q s :
 (1<=r)%Z -> 128<=P -> 64<=q<=limit P -> funding r f P q 3 s ->
 exists a,vmk s (sixGap P)=Some a /\ funding r f P (S q) 2 a.
Proof.
 intros R0 L Q F.
 assert (G:ranged P (sixGap P)).
 { unfold sixGap. split;[|exact (proj2 (six_bound P P (le_n _)))].
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (big_price P L). lia. }
 destruct (scale_marker r P (initialK f) (initialH f) q 3 s _ ltac:(lia) L Q (activeK f) F G)
   as (a & E & V).
 unfold sixGap in V. rewrite six_res in V. exists a. exact (conj E V).
Qed.
Lemma run_sixes r f P p js :
 (1<=r)%Z -> 128<=P -> Forall (fun i=>p+i<=P) js ->
 forall q s,64<=q -> q+length js<=limit P -> funding r f P q 2 s ->
 exists d,vtrain s (List.map (fun i=>(6*LpF (p+i))%N) js)=Some d /\
 funding r f P (q+length js) 2 d.
Proof.
 intros R0 L A. induction A as [|i js I F IH];intros q s Q C H;cbn [length] in *.
 - rewrite Nat.add_0_r. exists s. auto.
 - destruct (six_bound _ _ I) as (Y & U).
   destruct (bank_marker r (p4 P) (initialK f) (initialH f) q 2 s (6*LpF (p+i))%N ltac:(lia)
     (small_cost P q L ltac:(unfold limit in C;lia)) (big_price _ L) Q (activeK f) H
     ltac:(destruct f;[exact Y|exact (N2Z.is_nonneg _)]) U) as (a & E & B).
   rewrite six_res in B. cbn [List.map vtrain]. rewrite E.
   replace (q+S (length js)) with (S q+length js) by lia.
   exact (IH (S q) _ ltac:(lia) ltac:(lia) B).
Qed.
Lemma whole_train r f P q s :
 (1<=r)%Z -> 128<=P -> 64<=q -> q+P+1<=limit P -> funding r f P q 3 s ->
 exists d,vtrain s (sixGap P::dtsN P)=Some d /\ funding r f P (q+P+1) 2 d.
Proof.
 intros R0 L Q U H. destruct (start_six r f P q s R0 L ltac:(lia) H) as (a & E & D).
 cbn [vtrain]. rewrite E. replace (q+P+1) with (S q+P) by lia.
 exact (scale_six r P (initialK f) (initialH f) P ltac:(lia) L (activeK f)
    (le_n _) (S q) a ltac:(lia) ltac:(lia) D).
Qed.

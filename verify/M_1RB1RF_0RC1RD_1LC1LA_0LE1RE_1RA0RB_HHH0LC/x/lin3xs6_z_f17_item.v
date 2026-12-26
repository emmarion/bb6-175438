(* lin3xs6_z_f17_item: lin3f17_item WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f17_item. *)
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e17_val lin3e35_hcr lin3e105_skel lin3e108_l1 lin3e111_int lin3e111_marg lin3e123_tg lin3e331_unit lin3e525_tick lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3f17_item.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Section Row.
Variables (mg:Z) (kk:kd) (hh:nat).
Hypothesis R1:(1<=mg)%Z.
Hypothesis Jv:kk<>KV.
Definition creditG P q b := margin mg (p4 P) kk hh q b.
Lemma high_first P q s :
 128<=P -> 64<=q<=limit P -> creditG P q 3 s ->
 exists a,vmk s (sixGap P)=Some a /\ creditG P (S q) 2 a.
Proof.
 intros L Q F.
 assert (G:ranged P (sixGap P)).
 { unfold sixGap. split;[|exact (proj2 (six_bound P P (le_n _)))].
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (big_price P L). lia. }
 destruct (scale_marker mg P kk hh q 3 s _ ltac:(lia) L Q Jv F G)
   as (a & E & V).
 unfold sixGap in V. rewrite six_res in V. exists a. exact (conj E V).
Qed.
Lemma high_series P p js :
 128<=P -> Forall (fun i=>p+i<=P) js ->
 forall q s,64<=q -> q+length js<=limit P -> creditG P q 2 s ->
 exists d,vtrain s (List.map (fun i=>(6*LpF (p+i))%N) js)=Some d /\
 creditG P (q+length js) 2 d.
Proof.
 intros L A. induction A as [|i js I F IH];intros q s Q C H;cbn [length] in *.
 - rewrite Nat.add_0_r. exists s. auto.
 - destruct (six_bound _ _ I) as (Y & U).
   destruct (bank_marker mg (p4 P) kk hh q 2 s (6*LpF (p+i))%N ltac:(lia)
     (small_cost P q L ltac:(unfold limit in C;lia)) (big_price _ L) Q Jv H
     ltac:(unfold mkGc;destruct kk;try lia;congruence) U) as (a & E & B).
   rewrite six_res in B. cbn [List.map vtrain]. rewrite E.
   replace (q+S (length js)) with (S q+length js) by lia.
   exact (IH (S q) _ ltac:(lia) ltac:(lia) B).
Qed.
Lemma paid_train P q s :
 128<=P -> 64<=q -> q+P+1<=limit P -> creditG P q 3 s ->
 exists d,vtrain s (sixGap P::dtsN P)=Some d /\ creditG P (q+P+1) 2 d.
Proof.
 intros L Q U H. destruct (high_first P q s L ltac:(lia) H) as (a & E & D).
 cbn [vtrain]. rewrite E. replace (q+P+1) with (S q+P) by lia.
 exact (scale_six mg P kk hh P ltac:(lia) L Jv
    (le_n _) (S q) a ltac:(lia) ltac:(lia) D).
Qed.
Lemma splice_read P p q s g :
 128<=P -> p<=P -> 64<=q -> q+2<=limit P -> creditG P q 2 s ->
 (4<=Z.of_N g)%Z -> (Z.of_N g<=64*p4 P)%Z -> (BQ (S q)<=Z.of_N (sixGap p))%Z ->
 exists d,vtrain s [g;sixGap p]=Some d /\ creditG P (q+2) 2 d.
Proof.
 intros L J Q U F G4 B G.
 destruct (bank_marker mg (p4 P) kk hh q 2 s g ltac:(lia)
    (small_cost P q L ltac:(unfold limit in U;lia)) (big_price _ L) Q Jv
    F ltac:(unfold mkGc;destruct kk;try lia;congruence) B) as (a & E & V).
 assert (C:(mkGc kk (rN g) (S q)<=Z.of_N (sixGap p))%Z).
 { pose proof (proj1 (six_bound p P J)) as Y6. unfold sixGap in *. unfold mkGc. destruct kk,(rN g) as [|[|[|[|[|b]]]]];try lia;congruence. }
 destruct (bank_marker mg (p4 P) kk hh (S q) _ a _ ltac:(lia)
    (small_cost P (S q) L ltac:(unfold limit in U;lia)) (big_price _ L) ltac:(lia)
    Jv V C (proj2 (six_bound p P J))) as (d & W & H).
 unfold sixGap in H. rewrite six_res in H. exists d. cbn [vtrain]. rewrite E,W.
 replace (q+2) with (S (S q)) by lia. auto.
Qed.
Theorem lean_train P p q s t :
 let j:=P-p-1 in
 128<=P -> 1<=p<P -> 64<=q -> q+P+2<=limit P -> creditG P q 3 s ->
 (4<=Z.of_N (t-2)%N)%Z -> (Z.of_N (t-2)%N<=64*p4 P)%Z -> (BQ (S (S q+j))<=Z.of_N (sixGap p))%Z ->
 exists d,vtrain s ((sixGap P::leanGs p j t)++dtsN p)=Some d /\ creditG P (q+P+2) 2 d.
Proof.
 intros j L J Q U F G4 B G.
 destruct (high_first P q s L ltac:(lia) F) as (a & E & D).
 assert (H:Forall (fun i=>p+i<=P) (rev (seq 1 j))).
 { apply Forall_forall. intros i I. apply in_rev in I. apply in_seq in I. unfold j in *. lia. }
 assert (A:length (rev (seq 1 j))=j) by now rewrite length_rev,length_seq.
 destruct (high_series P p _ L H (S q) a ltac:(lia) ltac:(unfold j in *;lia) D)
   as (b & X & Y). rewrite A in Y.
 destruct (splice_read P p (S q+j) b (t-2)%N L ltac:(lia) ltac:(lia)
   ltac:(unfold j in *;lia) Y G4 B G) as (c & Z0 & R).
 destruct (scale_six mg P kk hh p ltac:(lia) L Jv ltac:(lia)
   (S q+j+2) c ltac:(lia) ltac:(unfold j in *;lia) R) as (d & M & N0).
 exists d. split.
 - rewrite lean_fast. unfold fast_lean. cbn [app vtrain]. rewrite E,<-app_assoc,vtrain_app,X.
   rewrite vtrain_app. unfold sixGap in Z0. rewrite Z0. exact M.
 - replace (q+P+2) with (S q+j+2+p) by (unfold j;lia). exact N0.
Qed.
End Row.

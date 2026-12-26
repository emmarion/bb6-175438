(* lin3xs6_z_e727_middle: lin3e727_middle WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3e727_middle. *)
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val lin3e105_skel lin3e108_l1 lin3e111_int lin3e111_marg lin3e123_tg lin3e331_unit lin3e525_tick lin3e707_cost lin3e707_train lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e727_middle.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma splice_pair r f P p q s g :
 (1<=r)%Z -> 128<=P -> p<=P -> 64<=q -> q+2<=limit P -> funding r f P q 2 s ->
 (4<=Z.of_N g<=64*p4 P)%Z -> (BQ (S q)<=Z.of_N (sixGap p))%Z ->
 exists d,vtrain s [g;sixGap p]=Some d /\ funding r f P (q+2) 2 d.
Proof.
 intros R0 L J Q U F B G.
 destruct (bank_marker r (p4 P) (initialK f) (initialH f) q 2 s g ltac:(lia)
    (small_cost P q L ltac:(unfold limit in U;lia)) (big_price _ L) Q (activeK f)
    F ltac:(destruct f;[exact (proj1 B)|exact (N2Z.is_nonneg _)]) (proj2 B)) as (a & E & V).
 assert (C:(mkGc (initialK f) (rN g) (S q)<=Z.of_N (sixGap p))%Z).
 { pose proof (BQ_ge (S q)). destruct f;cbn [initialK mkGc];destruct (rN g) as [|[|[|[|[|b]]]]];lia. }
 destruct (bank_marker r (p4 P) (initialK f) (initialH f) (S q) _ a _ ltac:(lia)
    (small_cost P (S q) L ltac:(unfold limit in U;lia)) (big_price _ L) ltac:(lia)
    (activeK f) V C (proj2 (six_bound p P J))) as (d & W & H).
 unfold sixGap in H. rewrite six_res in H. exists d. cbn [vtrain]. rewrite E,W.
 replace (q+2) with (S (S q)) by lia. auto.
Qed.
Theorem short_train r f P p q s t :
 let j:=P-p-1 in
 (1<=r)%Z -> 128<=P -> 1<=p<P -> 64<=q -> q+P+2<=limit P -> funding r f P q 3 s ->
 (4<=Z.of_N (t-2)%N<=64*p4 P)%Z -> (BQ (S (S q+j))<=Z.of_N (sixGap p))%Z ->
 exists d,vtrain s ((sixGap P::leanGs p j t)++dtsN p)=Some d /\ funding r f P (q+P+2) 2 d.
Proof.
 intros j R0 L J Q U F B G.
 destruct (start_six r f P q s R0 L ltac:(lia) F) as (a & E & D).
 assert (H:Forall (fun i=>p+i<=P) (rev (seq 1 j))).
 { apply Forall_forall. intros i I. apply in_rev in I. apply in_seq in I. unfold j in *. lia. }
 assert (A:length (rev (seq 1 j))=j) by now rewrite length_rev,length_seq.
 destruct (run_sixes r f P p _ R0 L H (S q) a ltac:(lia) ltac:(unfold j in *;lia) D)
   as (b & X & Y). rewrite A in Y.
 destruct (splice_pair r f P p (S q+j) b (t-2)%N R0 L ltac:(lia) ltac:(lia)
   ltac:(unfold j in *;lia) Y B G) as (c & Z0 & R).
 destruct (scale_six r P (initialK f) (initialH f) p ltac:(lia) L (activeK f) ltac:(lia)
   (S q+j+2) c ltac:(lia) ltac:(unfold j in *;lia) R) as (d & M & N0).
 exists d. split.
 - rewrite lean_fast. unfold fast_lean. cbn [app vtrain]. rewrite E,<-app_assoc,vtrain_app,X.
   rewrite vtrain_app. unfold sixGap in Z0. rewrite Z0. exact M.
 - replace (q+P+2) with (S q+j+2+p) by (unfold j;lia). exact N0.
Qed.

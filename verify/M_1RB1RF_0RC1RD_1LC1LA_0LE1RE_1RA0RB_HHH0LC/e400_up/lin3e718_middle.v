From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val lin3e105_skel lin3e108_l1 lin3e111_int lin3e111_marg lin3e123_tg lin3e331_unit lin3e525_tick lin3e707_cost lin3e707_train lin3e714_step lin3e714_train.
Import ListNotations.
From L3 Require Import lin3e718_six lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma splice_read P p q s g :
 128<=P -> p<=P -> 64<=q -> q+2<=limit P -> credit P q 2 s ->
 (Z.of_N g<=64*p4 P)%Z -> (BQ (S q)<=Z.of_N (sixGap p))%Z ->
 exists d,vtrain s [g;sixGap p]=Some d /\ credit P (q+2) 2 d.
Proof.
 intros L J Q U F B G.
 destruct (bank_marker 9 (p4 P) KE 1 q 2 s g ltac:(lia)
    (small_cost P q L ltac:(unfold limit in U;lia)) (big_price _ L) Q ltac:(discriminate)
    F (N2Z.is_nonneg _) B) as (a & E & V).
 assert (C:(mkGc KE (rN g) (S q)<=Z.of_N (sixGap p))%Z).
 { unfold mkGc. destruct (rN g) as [|[|[|[|[|b]]]]];lia. }
 destruct (bank_marker 9 (p4 P) KE 1 (S q) _ a _ ltac:(lia)
    (small_cost P (S q) L ltac:(unfold limit in U;lia)) (big_price _ L) ltac:(lia)
    ltac:(discriminate) V C (proj2 (six_bound p P J))) as (d & W & H).
 unfold sixGap in H. rewrite six_res in H. exists d. cbn [vtrain]. rewrite E,W.
 replace (q+2) with (S (S q)) by lia. auto.
Qed.
Theorem lean_train P p q s t :
 let j:=P-p-1 in
 128<=P -> 1<=p<P -> 64<=q -> q+P+2<=limit P -> credit P q 3 s ->
 (Z.of_N (t-2)%N<=64*p4 P)%Z -> (BQ (S (S q+j))<=Z.of_N (sixGap p))%Z ->
 exists d,vtrain s ((sixGap P::leanGs p j t)++dtsN p)=Some d /\ credit P (q+P+2) 2 d.
Proof.
 intros j L J Q U F B G.
 destruct (high_first P q s L ltac:(lia) F) as (a & E & D).
 assert (H:Forall (fun i=>p+i<=P) (rev (seq 1 j))).
 { apply Forall_forall. intros i I. apply in_rev in I. apply in_seq in I. unfold j in *. lia. }
 assert (A:length (rev (seq 1 j))=j) by now rewrite length_rev,length_seq.
 destruct (high_series P p _ L H (S q) a ltac:(lia) ltac:(unfold j in *;lia) D)
   as (b & X & Y). rewrite A in Y.
 destruct (splice_read P p (S q+j) b (t-2)%N L ltac:(lia) ltac:(lia)
   ltac:(unfold j in *;lia) Y B G) as (c & Z0 & R).
 destruct (scale_six 9 P KE 1 p ltac:(lia) L ltac:(discriminate) ltac:(lia)
   (S q+j+2) c ltac:(lia) ltac:(unfold j in *;lia) R) as (d & M & N0).
 exists d. split.
 - rewrite lean_fast. unfold fast_lean. cbn [app vtrain]. rewrite E,<-app_assoc,vtrain_app,X.
   rewrite vtrain_app. unfold sixGap in Z0. rewrite Z0. exact M.
 - replace (q+P+2) with (S q+j+2+p) by (unfold j;lia). exact N0.
Qed.

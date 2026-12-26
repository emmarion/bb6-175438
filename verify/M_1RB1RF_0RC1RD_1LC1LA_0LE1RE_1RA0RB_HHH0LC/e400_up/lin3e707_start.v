From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e37_lean lin3e89_tokj lin3e92_inv lin3e707_guard lin3e707_token lin3e36_res lin3e96_ind lin3e705_end lin3e331_read lin3e56_memo lin3e72_ind lin3e72_join lin3e109_num lin3e123_ea lin3e130_ind lin3e707_train lin3e707_lead lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma init_margin m fb :
 let k:=S m+2 in Nat.even m=true ->
 exists b, snug k K1 0 (PK k+4) b (sEA m fb).
Proof.
 intros k E.
 pose proof (ea_start m fb E) as A. cbv zeta in A. fold (sEA m fb) in A.
 destruct (ro_basic (S m) (seqL m) ltac:(lia)
   ltac:(rewrite Nat.odd_succ;exact E) (memo_seq_closed m))
   as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & V & _).
 assert (R:S (4*lp (seqL m)+11)=PK k+4) by (unfold PK,k;lia).
 rewrite R in A.
 eexists. eapply safe_start;[exact A| |].
 - replace (PK k+4) with (S (S (S (S (PK k))))) by lia.
   rewrite !p4S'. ring.
 - pose proof (large_scale k ltac:(unfold k;lia)). lia.
Qed.
Definition front m := let k:=S m+2 in lin3e331_read.lead k (nnL m) 3 (L6K k).
Theorem lead_pass m fb :
 let k:=S m+2 in Nat.even m=true -> leftCount m=1 ->
 exists d, vtrain (sEA m fb) (front m)=Some d /\ snug k K1 0 (PK k+7) 2 d.
Proof.
 intros k E L. destruct (init_margin m fb E) as [b B].
 set (i:=i0K k+(nnL m-2)).
 destruct (terminal_cap m E L) as (X & T). fold k i in X,T.
 assert (A:3<=k) by (unfold k;lia).
 destruct (mark_price k i 4 A ltac:(lia) X T) as (H & _).
 pose proof (tokJ_anti k i 3 4 ltac:(lia) ltac:(lia) ltac:(unfold expOK in X;lia)) as J.
 destruct (mark_price k i 3 A ltac:(lia) ltac:(unfold expOK in *;lia) ltac:(lia)) as (G & _).
 destruct (last_gap k A) as (D & R).
 pose proof (proj1 (large_scale k A)) as Q.
 assert (Y:Forall (broad k) [mark k i 3;mark k i 4]) by (constructor;[exact G|constructor;[exact H|constructor]]).
 destruct (broad_train k K1 0 _ _ A ltac:(discriminate) Y D (PK k+4) b _
   ltac:(unfold PK;lia) ltac:(cbn [length];unfold PK,ceiling;rewrite Nat.pow_2_r;nia) B)
    as (d & F & U).
 rewrite R in U. cbn [length] in U.
 replace (PK k+4+2+1) with (PK k+7) in U by lia.
 exists d. exact (conj F U).
Qed.

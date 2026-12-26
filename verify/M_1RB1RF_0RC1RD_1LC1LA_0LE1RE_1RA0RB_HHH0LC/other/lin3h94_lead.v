From Coq Require Import Arith List ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e83_law lin3e89_tokj lin3e92_crossz lin3e92_inv lin3e707_token lin3e36_res lin3e96_ind lin3e137_cnt lin3e478_seed lin3e130_ind lin3e707_train lin3e707_lead lin3e93_sweep lin3e707_start lin3h94_tail lin3h94_fold.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma terminal_capO o m :
 let k:=S m+2 in let i:=i0K k+(nnL m-2) in
 Nat.even m=true -> leftCountO o m=1 ->
 expOK i 4 /\ (capK k<=tokJ k i 4)%Z.
Proof.
 intros k i E L. pose proof (final_expO o m E L) as D. cbv zeta in D.
 unfold tailSeedO in D. rewrite E,L in D.
 change (expOK i 4) in D. split;[assumption|].
 destruct (seed_casesO o m) as (_ & T).
 unfold tailSeedO in T. rewrite E,L in T.
 pose proof (stack_eqO o m) as H. fold k in H.
 assert (N:2<=nnL m).
 { unfold nnL. pose proof (kL_ge m). pose proof (Nat.Div0.mul_div_le (S m+2) 2).
   unfold kL,i0K in *. rewrite E. lia. }
 pose proof (align_lastO o m i 0 ltac:(unfold i;lia)) as Z. cbv zeta in Z.
 replace (m+3) with k in T,Z by (unfold k;lia).
 exact (price_fit k i 2 (start_at k (tailOffsetO o m)) ltac:(unfold k;lia) ltac:(lia) D T).
Qed.
Theorem lead_passO o m fb :
 let k:=S m+2 in Nat.even m=true -> leftCountO o m=1 ->
 exists d, vtrain (sEA m fb) (front m)=Some d /\ snug k K1 0 (PK k+7) 2 d.
Proof.
 intros k E L. destruct (init_margin m fb E) as [b B].
 set (i:=i0K k+(nnL m-2)).
 destruct (terminal_capO o m E L) as (X & T). fold k i in X,T.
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

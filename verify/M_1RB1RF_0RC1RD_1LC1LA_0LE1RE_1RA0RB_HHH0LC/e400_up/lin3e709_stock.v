From Coq Require Import Arith List ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e37_lean lin3e707_token lin3e108_l1s lin3e707_train lin3e331_unit lin3e107_cfold.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e9_inv lin3e708_chain lin3e705_gate lin3e705_end lin3e708_row lin3e709_unpaid lin3e709_finish lin3e709_walk lin3e702_case lin3e221_loop lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition sweepSize n q :=
 let k:=level n in PK k+7+stock n q*(PK k+3)+tailWait q-4.
Theorem read_stock n q g s :
 let k:=level n in
 7<=k -> lowerBand k q -> Nat.even (S n)=true -> leftCount (S n)=1 ->
 (L6K k<=g)%N -> snug k K1 0 (PK k+7) 2 s ->
 exists d obj len,StepOKC s obj len d /\
 atGap k (Nat.even (stock n q)) (sweepSize n q) d /\
 (forall R,den (runsL k (objects n q g) R) 0inf=obj (trailR [g] (den R 0inf))).
Proof.
 intros k K H E L P F.
 destruct (object_series n q g K H P) as (A & B).
 unfold tailSeed in A. rewrite E,L in A. fold k in A,B.
 change (series k g (tailWait q) 3 (stock n q) (objects n q g)) in A.
 pose proof (proj1 (large_scale k ltac:(lia))) as U.
 destruct (series_walk k _ _ _ _ _ ltac:(lia) A
    false (PK k+7) s ltac:(unfold PK;lia) ltac:(lia) F)
   as (a & w & xs & obj & len & D & V & X & (pre & o & O & I) & Y & Z).
 change (lastSide false (stock n q)) with (Nat.even (stock n q)) in V,Y.
 rewrite (oldest_exact _ _ _ _ _ K H P O) in I.
 apply app_inv_tail in I. subst xs.
 destruct (fourth_room n q K H) as (_ & _ & _ & R).
 pose proof (proj1 (fourth_amount k q K H)) as J. fold k in R. rewrite <-R in J.
 destruct (three_res k _ (tailWait q) ltac:(lia) ltac:(unfold tailWait;lia) J X)
    as (x & y & z & T & M).
 change (lastThree n q=[x;y;z]) in T.
 rewrite T in X,Y,Z. cbn [length] in Y.
 assert (S0:64<=w /\ w+3<=ceiling k).
 { assert (Q:5<=tailWait q) by (unfold tailWait;lia).
   destruct (Nat.even (stock n q));unfold PK in *;lia. }
 destruct (final_train k (Nat.even (stock n q)) w a x y z ltac:(lia) (proj1 S0) (proj2 S0) X M V)
   as (d & H1 & H2).
 pose proof (StepOKC_trans _ _ _ _ _ _ _ D (vtrainC_ok _ _ _ H1)) as Step.
 exists d. do 2 eexists. split;[exact Step|]. split.
 - unfold sweepSize. fold k.
   replace (PK k+7+stock n q*(PK k+3)+tailWait q-4)
    with (w+3-(if Nat.even (stock n q) then 1 else 0))
    by (destruct (Nat.even (stock n q));lia). exact H2.
 - intro r. rewrite Z,trailR_app,markers. reflexivity.
Qed.

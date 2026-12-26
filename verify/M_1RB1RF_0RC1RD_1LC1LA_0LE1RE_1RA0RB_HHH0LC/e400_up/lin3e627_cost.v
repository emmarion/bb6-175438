From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e15_ucls lin3e530_ledger lin3e567_order lin3e569_rank lin3e570_row lin3e573_order lin3e587_edge lin3e594_edge lin3e594_row lin3e594_walk.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition failsPrice d r u :=
 LvD d /\ (0<=capital d r)%Z /\ 0<u /\
 inRange d r (u-1) /\ (dM d<rowPrice d r u)%Z.
Definition landsUntil d r u :=
 forall i,i<=u/2 -> (dlo d<=valueAt d r u i<=dM d)%Z ->
 LandG (dcl d) (dP d) (Z.to_N (valueAt d r u i)).
Definition firstLoss d r u j :=
 firstOver (dM d) (valueAt d r u) (u/2) j /\
 (forall i,i<=u/2 -> ((dlo d<=valueAt d r u i<=dM d)%Z <-> i<j)) /\
 throughRow d r u j.
Theorem row_loss d r u :
 failsPrice d r u -> landsUntil d r u -> exists! j,firstLoss d r u j.
Proof.
 intros (D & B & U & W & X) A.
 destruct (first_over (dM d) (valueAt d r u) (u/2) X) as (j & J & Only).
 exists j. split;[|intros i [T _];exact (Only _ T)].
 split;[exact J|]. destruct J as (M & Over & Before).
 pose proof (Nat.Div0.mul_div_le u 2) as P.
 assert (E:forall i,i<=u/2 -> ((dlo d<=valueAt d r u i<=dM d)%Z <-> i<j)).
 { intros i I. split.
   - intros [_ Q]. apply Nat.lt_nge. intro H.
     pose proof (mark_order d r u j u i D B ltac:(lia) ltac:(lia) (le_n _) H). lia.
   - intro H. split;[|exact (Before i H)].
     pose proof (mark_order d r 0 0 u i D B ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as G.
     unfold valueAt,passAt in G. rewrite marker_zero in G by exact (proj1 (proj2 D)).
     exact (Z.le_trans _ _ _ (proj1 W) G). }
 split;[exact E|]. apply keep_suffix;[exact M|].
 apply cross_paid;[exact D|exact (previous_saved _ _ _ _ D B W M)|lia|].
 intros i I. pose proof (proj2 (E i ltac:(lia)) I) as L.
 split;[pose proof (proj1 (proj2 (proj2 (proj2 D))));lia|exact (A i ltac:(lia) L)].
Qed.

From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e229_hit lin3e41_tow lin3e42_fast lin3e570_row lin3e570_slots lin3e570_block lin3e391_narrow lin3e573_order lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition hitAt d r u :=
 hitValue (dP d) (rowPrice d r (u+3)) (Z.of_N (feeAt d r u)).
Lemma row_hit d r u :
 RegA (dP d) -> (0<=capital d r)%Z ->
 (forall h,S u<=h<=u+3 -> rowFund d r h) ->
 (0<=hitAt d r u /\ 4*hitAt d r u<=p4 (2*S (dP d)+2))%Z.
Proof.
 intros R B F. pose proof (proj1 (proj1 (F (S u) ltac:(lia)))) as D.
 destruct (price_bounds _ _ _ (F (S u) ltac:(lia))) as [Y _].
 destruct (price_bounds _ _ _ (F (S (S u)) ltac:(lia))) as [A C].
 pose proof (proj2 (price_bounds _ _ _ (F (u+3) ltac:(lia)))) as X.
 exact (narrow_value d (rowPrice d r (S u)) (rowPrice d r (S (S u))) (rowPrice d r (u+3))
    D R (conj Y (row_order d r (S u) (u+3) D B ltac:(lia))) A C X).
Qed.

From L3 Require lin3e229_hit lin3e288_class lin3e41_tow lin3e570_block lin3e570_row lin3e570_slots lin3e570_tune lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e229_hit lin3e41_tow lin3e288_class lin3e570_row lin3e570_slots lin3e570_tune lin3e570_block lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition shortGate d r :=
 (forall h,1<=h<=4 -> rowFund d r h) /\
 permits d (rowPrice d r 4) (feeAt d r 1) /\
 (4*hitValue (dP d) (rowPrice d r 4) (Z.of_N (feeAt d r 1))<=p4 (2*S (dP d)+2))%Z.
Lemma price_cap d r h : rowFund d r h ->
 (0<=rowPrice d r h /\ 4*rowPrice d r h<=4^Z.of_nat (dP d))%Z.
Proof.
 intro A. pose proof (price_bounds d r h A). pose proof (max_width _ (proj1 (proj1 A))). lia.
Qed.
Local Transparent lin3e257_gate.outR.

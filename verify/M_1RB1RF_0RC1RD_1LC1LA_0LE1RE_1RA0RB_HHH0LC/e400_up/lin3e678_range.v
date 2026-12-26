From L3 Require lin3b1_jump lin3e108_end lin3e15_cross lin3e15_ucls.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e15_ucls lin3e15_cross lin3e108_end.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque UKg lin3e9_unit.AP LpN.
Definition startBand cl K :=
 (2*Z.of_N (LpN K)+6-Z.of_N (ub cl)-uD cl)%Z.
Definition endBand cl K := (UKg K-Z.of_N (RloG cl K))%Z.
Lemma band_range cl K D :
 1<=K ->
 (RangeZG cl K (UKg K-D) <->
  (startBand cl K<=D<=endBand cl K /\ D<startBand cl K+2*4^Z.of_nat (S K))%Z).
Proof.
 intro H. pose proof (AP_UKg K H). unfold RangeZG,startBand,endBand. lia.
Qed.

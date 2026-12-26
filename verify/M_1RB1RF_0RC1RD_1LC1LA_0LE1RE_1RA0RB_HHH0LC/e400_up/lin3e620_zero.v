From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e213_train lin3e214_end lin3e233_mark lin3e233_train lin3e366_train lin3e401_scale lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e107_cfold lin3e609_death lin3e401_first lin3e620_ceil.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma zero_upper z p I B :
 enoughV z p I -> Z.of_nat B<=p4 (p+S z) ->
 zeroToken z p I B<=128*p4 (p+S z).
Proof.
 intros (_ & _ & H) C.
 pose proof (four_pos (S (S p))). pose proof (four_pos p). pose proof (four_pos (S z)).
 assert (D:p4 p*(16*I+32)<=p4 p*(48*p4 (S z))) by (apply Z.mul_le_mono_nonneg_l;lia).
 unfold zeroToken. replace (S (z+p+2)) with (S (S (p+S z))) by lia.
 replace (p4 p*(48*p4 (S z))) with (48*p4 (p+S z)) in D by (rewrite p4plus;ring).
 pose proof (four_pos (p+S z)). rewrite (fourS (S (p+S z))),(fourS (p+S z)). lia.
Qed.
Lemma price_zero q e p b I j W n g :
 let z:=sizeD q (e-2) in let y:=(p+S z)%nat in
 scales3 q (e-2) -> far_scale z p ->
 Z.of_nat j<=76*p4 q -> Z.of_nat b<=p4 (z3 q (e-2)) ->
 enoughV z p I ->
 Z.of_nat n+Z.of_nat (cl KV [0%nat] W)+Z.of_nat g=
 Z.of_nat (j+trainMass (S (S (e-2)))+14)+Z.of_nat b ->
 zeroToken z p I (n+cl KV [0%nat] W+N.to_nat (N.of_nat g))<=128*p4 y.
Proof.
 intros z y Scale Size Cap Top E L.
 pose proof (paid_ceiling _ _ _ _ _ Scale Size Cap Top) as D.
 fold z y in D. apply zero_upper;[exact E|]. rewrite Nat2N.id. unfold y,z in *. rewrite !Nat2Z.inj_add in *. lia.
Qed.

From BusyCoq Require Import Individual62.
From L3 Require Import lin3b1_jump lin3e8_arith lin3e9_unit lin3e11_inv lin3e18_inv lin3e26_step.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Definition nextRs (K cr : Z) (rs : list Z) (grow : bool) : list Z :=
  let rz' := removelast (trR K (256 * hd 0 rs + cr) (map (gOut K) rs)) in
  if grow then rz' ++ [reOf cr (last rs 0)] else rz'.
Lemma nextRs_eq P0 h c cr rs grow : (1400 <= 2 * LpN (2 * P0 + 2))%N -> TrG (2 * P0 + 2) h c cr rs ->
  nextRs (KR (2 * P0 + 2)) cr rs grow =
  if grow then rzNext P0 cr rs ++ [reOf cr (last rs 0)] else rzNext P0 cr rs.
Proof.
  intros HL (_ & Hr & _). assert (HP : (1 <= 2 * P0 + 2)%nat) by lia.
  unfold nextRs, rzNext. rewrite (gz_gapsOf _ rs HP HL Hr). reflexivity.
Qed.

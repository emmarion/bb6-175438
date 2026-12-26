From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3m3_child.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.

Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma jump_progress F s k b l n r :
 famOK F -> s <= maxSN F -> 0 < k -> k <= s -> usedFN F s k <= b ->
 cfgR l n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> [S0]^^(N.to_nat b) *> r)
 -[tm]->+ cfgR l (3*N.to_nat k+n) (enc (fst (phiFN F (s-k))))
 (tc (snd (phiFN F (s-k))) *> [S0]^^(N.to_nat (b-usedFN F s k)) *> r).
Proof.
  intros A B C D E. destruct (phi_jump_N _ _ _ _ l n r A B D E) as [t [P R]].
  destruct t; [lia|exact (multistep_progress _ _ _ _ R)].
Qed.
From Coq Require Import String.
Local Open Scope string_scope.

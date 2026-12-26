From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e619_width lin3e605_split lin3e605_dispatch lin3e584_plan.
Import ListNotations.
From L3 Require Import lin3e624_band lin3e628_start lin3e631_shape lin3e626_kind lin3e92_crossz.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque altitude P0K.
Lemma initial_budget k bare j gd rho :
 7<=k -> inRange k bare j gd ->
 widthBudget (nextKind (Swept bare) rho)
  (nextSize (Swept bare) j (altitude k 1) rho) (nextChild k) k.
Proof.
 intros K A. split;[exact (size_start _ _ _ _ _ A)|].
 assert (L:k<=P0K k).
 { pose proof (lK_lin k ltac:(lia)). change (k<=N.to_nat (23*lK k+4)). lia. }
 destruct A as (_ & _ & J & M & H).
 pose proof (headroom k). unfold nextSize,nextChild,Pnx.
 destruct (Nat.eqb rho (if bare then 0 else 1));[lia|].
 destruct bare;unfold farSize in *;[destruct (Nat.eqb rho 1);lia|lia].
Qed.

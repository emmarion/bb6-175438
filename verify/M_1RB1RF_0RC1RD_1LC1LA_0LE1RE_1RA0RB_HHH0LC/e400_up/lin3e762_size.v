From L3 Require lin3e20_zone lin3e35_kap lin3e41_tow lin3e584_plan lin3e584_row lin3e605_split lin3e618_range lin3e624_band lin3e626_kind lin3e628_ratio lin3e631_shape lin3e681_scale lin3e684_depth lin3e687_range lin3e92_crossz.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e35_kap lin3e584_row lin3e605_split lin3e584_plan lin3e631_shape lin3e626_kind lin3e92_crossz lin3e681_scale lin3e684_depth lin3e687_range.
Import ListNotations.
From L3 Require Import lin3e618_range lin3e624_band lin3e628_ratio.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque altitude P0K lin3e38_lvl.PL.
Lemma tall_row k z : 100*P0K k+100<=altitude k (S z).
Proof.
 induction z as [|z IH];[exact (ratio_again k)|].
 pose proof (altitude_line k (S z)) as A.
 pose proof (altitude_line k (S (S z))) as B.
 rewrite (Nat.add_succ_r 4 (S z)),show_PL in B. unfold Pnx in B. lia.
Qed.
Theorem shifted_budget k z bare j gd rho :
 z+7<=k -> fitsDepth k z bare j gd ->
 widthBudget (nextKind (Swept bare) rho)
  (nextSize (Swept bare) j (altitude k (S z)) rho)
  (S (Pnx (dP (profile k (S z))))) k.
Proof.
 intros K (_ & J & _). assert (L:k<=P0K k).
 { pose proof (lK_lin k ltac:(lia)). change (k<=N.to_nat (23*lK k+4)). lia. }
 rewrite price_at. pose proof (altitude_line k (S z)) as A.
 pose proof (tall_row k z) as B. unfold sizeLimit in J.
 unfold widthBudget,stableSize,nextKind,nextSize,Pnx.
 destruct bare;cbn [farSize] in *;
   destruct (Nat.eqb rho _);cbn [slack];
   try (destruct (Nat.eqb rho 1));repeat split;try trivial;lia.
Qed.

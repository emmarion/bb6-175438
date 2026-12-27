(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e138_to_e758_atom e17_to_f74_low e184_to_e227_upper e185_to_e650_third e224_to_e483_uniform e229_to_e233_mark
 e229_to_e302_slope e246_to_i25_sizes e27_to_xv8_fall e30_to_e40_chk e343_to_e695_law e409_to_h50_bridge e426_to_f44_endv e472_to_e741_even
 e491_to_e706_join e585_to_e684_depth e601_to_zh2_arm e84_to_zq_form e92_to_e509_factor.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e619_width.
Import List lin3e20_zone lin3e93_sweep lin3e35_kap lin3e38_lvl lin3e216_room lin3e514_deficit lin3e565_seed lin3e584_plan lin3e596_reserve
 lin3e597_height lin3e605_dispatch lin3e605_split.
Local Opaque p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e230_cost.thirdGap altitude lin3e573_guard.nextHeight contactHeight P0K.
Theorem headroom k :
 altitude k 1+3*P0K k=2*PL k 5+2.
Proof.
 change (altitude k 1+3*P0K k=2*Pnx (Pnx (thirdSize k))+2).
 destruct (first_cost k) as [A B]. destruct (reserve_prices k) as [C D].
 pose proof (exponent_distance k) as E.
 unfold PEof,thirdSize,Pnx in *. lia.
Qed.
Local Transparent P0K.
End lin3e619_width.

Module lin3e624_band.
Import lin3e20_zone lin3e35_kap lin3e38_lvl lin3e233_mark lin3e292_room lin3e619_width lin3e605_split lin3e605_dispatch lin3e584_plan.
Local Opaque altitude P0K.
Lemma ratio_again k :
 100*P0K k+100<=altitude k 1.
Proof.
 pose proof (headroom k) as E. cbn [PL] in E. unfold Pnx,PK in E. lia.
Qed.
End lin3e624_band.

Module lin3e762_size.
Import lin3e41_tow lin3e20_zone lin3e35_kap lin3e584_row lin3e605_split lin3e584_plan lin3e631_shape lin3e626_kind lin3e92_crossz lin3e681_scale
 lin3e684_depth lin3e687_range lin3e618_range lin3e624_band lin3e628_ratio.
Local Opaque altitude P0K lin3e38_lvl.PL.
Section Far. Context {ic:lin3e476_step.Far}.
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
 destruct ic,bare;cbn [farSize] in *;
   destruct (Nat.eqb rho _);cbn [slack];
   try (destruct (Nat.eqb rho 1));repeat split;try trivial;lia.
Qed.
End Far.
End lin3e762_size.

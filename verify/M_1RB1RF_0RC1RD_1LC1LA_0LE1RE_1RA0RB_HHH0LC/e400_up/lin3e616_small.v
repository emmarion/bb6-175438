From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e579_class lin3e570_row lin3e579_age lin3e42_fast lin3e579_speed lin3e579_tower lin3e267_class lin3e38_lvl lin3e270_range lin3e35_kap lin3e40_w3 lin3e40_x lin3e270_complete lin3e581_range lin3e572_depth lin3e579_capital lin3e550_first lin3e584_row lin3e584_plan lin3e586_orbit lin3e597_cut lin3e598_cash lin3e588_cost lin3e598_fund lin3e616_late lin3e573_order lin3e583_depth lin3e616_child lin3e616_exact lin3e584_cash lin3e587_inside.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma young_width k :
 7<=k -> let j:=childH k (rowIndex 1) in 2*S j<=PbK k /\ j<=PL k 2.
Proof.
 intros K j. pose proof (P3_ka k ltac:(lia)).
 unfold j,childH,span,rowIndex,PbK,P0K,lK. pose proof (LpN_lin (k-1)). lia.
Qed.
Lemma young_ok k : 7<=k -> LvD (profile k 1).
Proof.
 intros K. destruct (young_width k K) as [U V]. unfold childH in U,V.
 unfold profile. apply valid_descriptor;try lia.
 - exact (clsX_D _ (or_introl eq_refl)).
 - exact (higher_windows k (rowIndex 1) ltac:(lia) ltac:(unfold rowIndex;lia)).
Qed.
From L3 Require Import lin3e584_test.
Local Open Scope nat_scope.
Local Opaque amount altitude accountAt profile.
Lemma credit_one k z h m I : (0<=capital (profile k z) (amount k z))%Z ->
 routeLink I (rowAt k z h) (rowAt k (S z) m) -> 1<=m -> initialCredit k (S z).
Proof.
 intros B R U. split.
 - exact (route_positive _ _ _ R U B).
 - exact (route_aligned _ _ _ (rowIndex (S z)) R U eq_refl).
Qed.
Local Transparent accountAt.
Lemma link_next k z h m I : linked k z ->
 routeLink I (rowAt k z h) (rowAt k (S z) m) -> 1<=m -> linked k (S z).
Proof.
 intros B R U. exact (advance_rep (accountAt k z) (rowAt k z h) (rowAt k (S z) m) I B R U).
Qed.
Lemma start_link k x y :
 7<=k -> firstPrice k x -> thirdLimit k x y -> linked k 0.
Proof.
 intros K X Y.
 pose proof (fourth_account k x y K X Y) as A. rewrite <-(initial_plan k y 0 0) in A.
 unfold represents in A. cbv beta iota zeta delta [desc base planned cash] in A.
 exact A.
Qed.
Lemma use_credit k z :
 LvD (profile k z) -> RegA (dP (profile k z)) -> dent (profile k z)=false ->
 compatible (profile k z) -> initialCredit k z -> S (dh (profile k z))<=speed (rowIndex z)*3 ->
 linked k z -> sectionCost (accountAt k z) 1 -> rowFund (profile k z) (amount k z) 0.
Proof.
 intros D R E Q [B Age] T C Cost.
 pose proof (proj1 (exact_when_valid k z 1 D C) Cost) as F.
 apply (fund_inside _ _ 0 0 D R B F (le_n _)).
 apply (aligned_inside _ _ 0 0 D E R B F (le_n _)).
 exact (proj2 (youngest _ _ 0 D Q) (Age T)).
Qed.
Local Transparent profile.
Theorem small_fund k x y :
 7<=k -> k<60 -> firstPrice k x -> thirdLimit k x y -> localLink k ->
 rowFund (profile k 1) (amount k 1) 0.
Proof.
 intros K W X Y Link.
 apply (use_credit k 1 (young_ok k K) (regA_PL k 5 ltac:(lia)) eq_refl).
 - unfold profile. apply generated_class;[lia|].
   pose proof (proj1 (young_width k K)) as J. unfold childH in J. lia.
 - exact (credit_one k 0 13 1 _ (proj2 (fourth_band k x y K X Y)) Link (le_n 1)).
 - change (S (span k (rowIndex 1))<=192). unfold span,rowIndex. lia.
 - exact (link_next k 0 13 1 _ (start_link k x y K X Y) Link (le_n 1)).
 - exact (child_prices k K).
Qed.

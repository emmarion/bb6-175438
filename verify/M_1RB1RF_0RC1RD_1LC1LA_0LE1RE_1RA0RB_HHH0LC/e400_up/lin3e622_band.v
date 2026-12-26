From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e565_tail lin3e267_class lin3e572_depth lin3e573_guard lin3e550_first lin3e584_row lin3e584_plan lin3e586_gain lin3e586_orbit lin3e597_cut lin3e598_cash lin3e573_order lin3e622_money.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma equipped_three a d r h p :
 LvD d -> dlo d=(9*Z.of_nat (dP d)+111)%Z -> dM d=ceiling (dP d) ->
 represents a (rowDataOf d r h p) -> fitsAccount a 3 -> priceRange d r 3.
Proof.
 intros D J M (P & L & C & E) H. unfold fitsAccount in H. rewrite P,L,C,E in H.
 exact (proj2 (scalar_prices d r 3 D J M) H).
Qed.
Lemma band_three k x y :
 7<=k -> firstPrice k x -> thirdLimit k x y ->
 priceRange (profile k 0) (amount k 0) 3.
Proof.
 intros K X Y. pose proof (fourth_account k x y K X Y) as A.
 rewrite <-(initial_plan k y 0 0) in A.
 assert (D:LvD (profile k 0)) by (rewrite profile_zero;apply fifth_ok;lia).
 assert (H:fitsAccount (firstAccount k) 3).
 { split;[exact (proj1 (three_parent k K))|].
   rewrite <-(gain_terminal _ 3). exact (proj2 (three_parent k K)). }
 exact (equipped_three _ (profile k 0) (amount k 0) (thirdLength y) (nextHeight k)
   D (profile_low k 0) eq_refl A H).
Qed.

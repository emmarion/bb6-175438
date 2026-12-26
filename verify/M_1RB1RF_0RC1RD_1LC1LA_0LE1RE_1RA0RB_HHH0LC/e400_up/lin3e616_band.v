From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e565_seed lin3e565_tail lin3e521_scale lin3e267_class lin3e35_kap lin3e20_zone lin3e476_step lin3e514_deficit lin3e572_depth lin3e573_guard lin3e550_first lin3e564_request lin3e584_row lin3e584_plan lin3e586_gain lin3e586_orbit lin3e597_cut lin3e597_link lin3e598_cash lin3e616_price lin3e573_order.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma equipped a d r h p :
 LvD d -> dlo d=(9*Z.of_nat (dP d)+111)%Z -> dM d=ceiling (dP d) ->
 represents a (rowDataOf d r h p) -> fitsAccount a 1 -> priceRange d r 1.
Proof.
 intros D J M (P & L & C & E) H. unfold fitsAccount in H. rewrite P,L,C,E in H.
 exact (proj2 (scalar_prices d r 1 D J M) H).
Qed.
Lemma band_one k x y :
 7<=k -> firstPrice k x -> thirdLimit k x y ->
 priceRange (profile k 0) (amount k 0) 1.
Proof.
 intros K X Y. pose proof (fourth_account k x y K X Y) as A.
 rewrite <-(initial_plan k y 0 0) in A.
 assert (D:LvD (profile k 0)) by (rewrite profile_zero;apply fifth_ok;lia).
 assert (H:fitsAccount (firstAccount k) 1).
 { split;[exact (proj1 (parent_prices k K))|].
   rewrite <-(gain_terminal _ 1). exact (proj2 (parent_prices k K)). }
 exact (equipped _ (profile k 0) (amount k 0) (thirdLength y) (nextHeight k)
   D (profile_low k 0) eq_refl A H).
Qed.
Lemma linked_space k :
 7<=k -> altitude k 0+6<=PEof (dP (profile k 0)).
Proof.
 intro K.
 destruct (spacing_step _ _ (start_spacing k)) as (_ & A & _).
 destruct (spacing_step _ _ (proj1 (space_third k K))) as (_ & B & C).
 change (nextHeight k+6<=PEof (Pnx (thirdSize k))).
 change (PEof (thirdSize k)+jump_at k+1=riseHeight k+PEof (upstairs k)) in A.
 rewrite exponent_distance in A. unfold nextHeight. unfold P0K in A. lia.
Qed.

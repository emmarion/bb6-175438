From L3 Require Import e184_to_e227_upper e227_to_e335_child e232_to_e493_land e308_clock_to_five e308_factor_to_test e309_factors_to_numbers
 e83_to_e89_tokj.
From Coq Require Import Arith ZArith Lia.
From L3 Require lin3e27_geo lin3e310_exponent.
Import lin3e83_law lin3e224_class lin3e27_geo lin3e259_block lin3e308_narrow lin3e308_gate lin3e224_margin lin3e228_loop lin3e221_next lin3e259_index
 lin3e309_factors lin3e310_exponent.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition mark_room n j :=
 (22+36*Z.of_nat j<=Z.of_nat n+15*(Z.of_nat n/16))%Z.
Lemma two_room n : 49<=n -> mark_room n 2.
Proof.
 intro H. unfold mark_room.
 assert (B:(3<=Z.of_nat n/16)%Z) by (apply Z.div_le_lower_bound;lia). lia.
Qed.
Lemma price_window ka A Q j :
 2<=A -> largeExp ka (indexAt A Q) (waitingAt A Q) ->
 2<=j -> mark_room (markerAt A Q) j ->
 (2^68*meter ka A Q*muL lam2^Z.of_nat (markerAt A Q) <
  base_power ka*lam2^Z.of_nat (markerAt A Q))%Z ->
 window ka (indexAt A Q) (waitingAt A Q) j.
Proof.
 intros B E J R H.
 assert (N:0<markerAt A Q).
 { unfold mark_room in R. destruct (markerAt A Q);[change (22+36*Z.of_nat j<=0)%Z in R|];lia. }
 assert (T:4*markerAt A Q<=waitingAt A Q<=4*markerAt A Q+2).
 { unfold markerAt,waitingAt.
   pose proof (Nat.div_mod (Q+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (Q+1) 2 ltac:(lia)). lia. }
 unfold meter,amount,Yq,cqK,uK,base_power in H.
 replace (2+waitingAt A Q-2) with (waitingAt A Q) in H by (clear;lia).
 rewrite p2_pow in H.
 apply token_exponent in H;try (unfold pK,largeExp in *;lia).
 split;[exact E|]. split;[exact J|].
 unfold margin,smallIndex. unfold mark_room in R. lia.
Qed.

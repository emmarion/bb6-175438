From L3 Require lin3e224_class lin3e255_tick lin3e257_measured lin3e259_block lin3e259_index lin3e263_age lin3e27_geo lin3e290_peak lin3e302_test lin3e309_cost lin3e309_factors lin3e309_limit lin3e309_orbit lin3e38_k2.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e224_class lin3e38_k2 lin3e27_geo lin3e259_block lin3e259_index lin3e302_test lin3e309_factors lin3e309_limit lin3e255_tick lin3e257_measured lin3e263_age lin3e290_peak lin3e309_cost lin3e309_orbit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K lin3e38_fin.M2K currentR.
Theorem root_date ka A Q a v h b :
 3<=ka -> 2<=A -> largeExp ka (indexAt A Q) (waitingAt A Q) ->
 (fits_at (lowD ka v) (established A h b) Q (currentR ka A Q) (S a) <->
  root_fits ka A (Q+a)).
Proof.
 intros K L E.
 rewrite weight_criterion by (unfold lowD;apply root_ok;assumption).
 unfold weight_ok. rewrite Nat.sub_1_r. cbn [Nat.pred].
 change ((0<S a -> fits_weight lam2 (root_limit ka) (root_value ka A Q) (markerAt A (Q+a)) a)
  <-> root_fits ka A (Q+a)).
 unfold root_fits,fits_weight. rewrite exact_fit by (unfold lam2;lia).
 fold (root_limit ka) (root_value ka A (Q+a)).
 rewrite (value_orbit _ _ _ a K L E).
 split;[intro F;apply F;lia|auto].
Qed.
Lemma growth_positive l k x y g : (2<=l -> 0<=vL l k x -> 0<=x -> 0<g ->
 vL l k y=g*vL l k x -> 0<=y)%Z.
Proof.
 intros L V X G E. assert (B:(vL l k x<=vL l k y)%Z) by nia.
 unfold vL in B. nia.
Qed.
Theorem current_positive ka A Q a : 3<=ka -> 2<=A ->
 largeExp ka (indexAt A Q) (waitingAt A Q) -> (0<=currentR ka A Q)%Z ->
 (0<=currentR ka A (Q+a))%Z.
Proof.
 intros K L E X.
 exact (growth_positive lam2 (kap2K ka) (currentR ka A Q) (currentR ka A (Q+a)) (lam2^Z.of_nat a)%Z ltac:(unfold lam2;lia)
  (proj2 (proj2 (ratio_positive ka A Q K E))) X
  (proj1 (power_positive a)) (value_orbit _ _ _ a K L E)).
Qed.

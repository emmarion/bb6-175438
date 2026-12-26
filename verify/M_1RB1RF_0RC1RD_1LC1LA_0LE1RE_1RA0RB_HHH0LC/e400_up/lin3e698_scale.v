From L3 Require lin3e20_zone lin3e223_place lin3e27_geo lin3e302_pure lin3e305_poly lin3e305_room lin3e305_transfer lin3e309_factors lin3e311_factor lin3e39_inst lin3e547_unit lin3e549_second lin3e550_gain.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e20_zone lin3e27_geo lin3e39_inst lin3e223_place lin3e302_pure lin3e305_room lin3e305_poly lin3e305_transfer lin3e309_factors lin3e311_factor lin3e547_unit lin3e549_second lin3e550_gain.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque basePrice row_scale base_power root_power lin3e547_product.startMass lin3e83_law.pK lam3 factor.
Lemma constants :
 2^369*2^16*lam3<=2^20*lam2^3*lam3^2*(muL lam2*lam2^2) /\
 2^30*lam2^3*lam3^2*(muL lam2*lam2^2)<=2^380*2^16*lam3.
Proof. split;vm_compute;discriminate. Qed.
Lemma band X B V F l m L R a b :
 0<X -> 0<B -> 0<V -> 0<l -> 0<m -> 0<muL l ->
 0<=a -> 0<=b ->
 2^a*X<=V*B<=2^b*X ->
 2^20*X^3*l^3*m^2<=F<=2^30*X^3*l^3*m^2 ->
 2^369*2^16*m<=2^20*l^3*m^2*(muL l*l^2) ->
 2^30*l^3*m^2*(muL l*l^2)<=2^380*2^16*m ->
 L=F*(muL l*(l^2*V)) -> R=m*(2^16*X^4) ->
 2^(a+369)*R<=L*B<=2^(b+380)*R.
Proof.
 intros P Q T G M U A D [E H] [I J] C W -> ->.
 assert (N:0<=X^3*(V*B)) by (repeat apply Z.mul_nonneg_nonneg; try apply Z.pow_nonneg;lia).
 assert (S:0<=muL l*(l^2*V)*B) by (repeat apply Z.mul_nonneg_nonneg; try apply Z.pow_nonneg;lia).
 rewrite !Z.pow_add_r by lia.
 replace (F*(muL l*(l^2*V))*B) with (F*(muL l*(l^2*V)*B)) by ring.
 split.
 - refine (Z.le_trans _ _ _ _ (Z.mul_le_mono_nonneg_r _ _ _ S I)).
   transitivity ((2^20*l^3*m^2*(muL l*l^2))*(X^3*(V*B)));[|apply Z.eq_le_incl;ring].
   refine (Z.le_trans _ _ _ _ (Z.mul_le_mono_nonneg_r _ _ _ N C)).
   replace (2^a*2^369*(m*(2^16*X^4))) with ((2^369*2^16*m)*(X^3*(2^a*X))) by ring.
   apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact E].
 - refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_r _ _ _ S J) _).
   transitivity ((2^30*l^3*m^2*(muL l*l^2))*(X^3*(V*B)));[apply Z.eq_le_incl;ring|].
   refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_r _ _ _ N W) _).
   replace (2^b*2^380*(m*(2^16*X^4))) with ((2^380*2^16*m)*(X^3*(2^b*X))) by ring.
   apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact H].
Qed.
Local Transparent row_scale basePrice.
Theorem second_band k :
 (6<=k)%nat ->
 2^(568+2*Z.of_nat k)*row_scale k 1<=basePrice k*base_power k<=
 2^(587+2*Z.of_nat k)*row_scale k 1.
Proof.
 intro K. destruct (initial_ratio k K) as (P & Q & T & A).
 replace (568+2*Z.of_nat k) with (199+2*Z.of_nat k+369) by lia.
 replace (587+2*Z.of_nat k) with (207+2*Z.of_nat k+380) by lia.
 assert (G:2<=lam2) by (unfold lam2;lia).
 refine (band _ _ _ (factor (upperP k) lam2) lam2 lam3 (basePrice k) (row_scale k 1) (199+2*Z.of_nat k) (207+2*Z.of_nat k) P Q T
     ltac:(lia) ltac:(pose proof high_scale;lia) ltac:(unfold muL;lia)
     ltac:(lia) ltac:(lia) A _ (proj1 constants) (proj2 constants) eq_refl _).
 - exact (conj (factor_floor _ _ G) (factor_bound _ _ G)).
 - change (lam3*4^Z.of_nat (Pnx (upperP k))=lam3*(2^16*root_power k^4)).
   rewrite quartic_size. reflexivity.
Qed.

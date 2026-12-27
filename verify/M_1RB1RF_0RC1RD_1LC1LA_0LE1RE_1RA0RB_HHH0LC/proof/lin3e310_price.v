From Coq Require Import Arith ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma price_cut x X Y V C L U :
 0<x -> 0<X -> 0<L -> 2*L<=U -> 0<=V ->
 C<=2^36*X+V -> 2^105*Y*X<=V*x ->
 U*V<L*C -> 2^68*Y*U<x*L.
Proof.
 intros P Q A B D G R F.
 assert (H:U*V<2^37*X*L).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ V D B).
   pose proof (Z.mul_le_mono_nonneg_l _ _ L (Z.lt_le_incl _ _ A) G). nia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ U ltac:(lia) R).
 pose proof (proj1 (Z.mul_lt_mono_pos_r x _ _ P) H).
 apply (Z.mul_lt_mono_pos_r X);[lia|]. nia.
Qed.
Lemma grouped_bound c l n : 0<=n -> 0<l ->
 2^41*l<=c -> 2^671*l^16<=c^16 ->
 2^(41*n+15*(n/16))*l^n <= c^n.
Proof.
 intros N L A B.
 set (k:=n/16). set (r:=n mod 16).
 assert (K:0<=k) by (apply Z.div_pos;lia).
 assert (R:0<=r) by (apply Z.mod_pos_bound;lia).
 assert (E:n=16*k+r) by (apply Z.div_mod;lia).
 replace (41*n+15*k) with (671*k+41*r) by lia.
 rewrite E.
 rewrite !Z.pow_add_r by lia.
 rewrite !Z.pow_mul_r by lia.
 replace ((2^671)^k*(2^41)^r*((l^16)^k*l^r)) with
  ((2^671)^k*(l^16)^k*((2^41)^r*l^r)) by ring.
 rewrite <- !Z.pow_mul_l by lia.
 assert (I:0<=2^671*l^16) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
 assert (J:0<=2^41*l) by lia.
 apply Z.mul_le_mono_nonneg.
 - apply Z.pow_nonneg;assumption.
 - apply Z.pow_le_mono_l;split;assumption.
 - apply Z.pow_nonneg;assumption.
 - apply Z.pow_le_mono_l;split;assumption.
Qed.

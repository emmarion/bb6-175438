From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e309_factors lin3e38_k2 lin3e38_lvl lin3e223_place lin3e308_clock lin3e309_orbit lin3e321_compare lin3e322_limits lin3e311_bounds lin3e305_room lin3e318_ratio lin3e324_norm lin3e322_scale lin3e309_five lin3e259_block lin3e227_upper lin3e9_unit lin3e257_measured lin3e323_relay.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition costR j := 1000*muL lam2^Z.of_nat j.
Definition capR j b := b*lam2^Z.of_nat j*lam2.
Lemma ratioR i : 1*root_value 5 8 (196+i)=lam2^Z.of_nat i*root_value 5 8 196.
Proof. rewrite Z.mul_1_l. exact (value_orbit 5 8 196 i ltac:(lia) ltac:(lia) (five_exp 196)). Qed.
Lemma halfR l k r S : 2<=l -> 0<=r -> 2^2066*vL l k r<=S ->
 0<=vL l k r -> 2*k<=S.
Proof. intros L R B U. assert (A:2*vL l k r<=S) by lia. unfold vL in A. nia. Qed.
Local Opaque currentR kap2K vL.
Lemma shift_half ka : 2*kap2K ka<=row_scale ka 0 -> 2*kap2K ka<=lam2*sizeR ka.
Proof. exact (fun H=>H). Qed.
Lemma half5 : 2*kap2K 5<=lam2*sizeR 5.
Proof.
 apply (shift_half 5). exact (halfR lam2 (kap2K 5) (currentR 5 8 144) (row_scale 5 0)
  ltac:(unfold lam2;lia) (five_nonnegative 144) (proj1 (proj2 start_limits)) (proj1 start_limits)).
Qed.
Definition signs i j :=
 costR (Nat.pred j)*lam2^Z.of_nat i*(1005*rc)<=rs*1*capR (Nat.pred j) 4000 /\
 rs*1*capR j 15000<=costR j*lam2^Z.of_nat i*(995*rc).
Local Opaque AP tollL.
Lemma price_test ka v A Q j :
 (3<=ka)%nat -> 2*kap2K ka<=lam2*sizeR ka ->
 costR (Nat.pred j)*root_value ka A Q<=capR (Nat.pred j) 4000*sizeR ka ->
 capR j 15000*sizeR ka<=costR j*root_value ka A Q ->
 front_cost ka v A Q j.
Proof.
 intros K M H J. unfold root_value,costR,capR,sizeR in H,J.
 assert (L:10000<=lam2) by (clear;unfold lam2;lia).
 assert (B:2<=lam2) by (clear;unfold lam2;lia).
 destruct (gates_regular (upperP ka) lam2 (kap2K ka) (regPL ka 1 K) L
    (kap_all ka 0 K) M) as (_ & _ & W & T).
 split.
 - exact (cap_up lam2 (kap2K ka) (currentR ka A Q) (AP (upperP ka)) (Z.of_nat (Nat.pred j)) 4000 (4^Z.of_nat (upperP ka)) B W H).
 - exact (over_bound (lowD ka v) (currentR ka A Q) j _ B
    (cap_down lam2 (kap2K ka) (currentR ka A Q) (tollL (upperP ka)) (Z.of_nat j) 15000 (4^Z.of_nat (upperP ka)) B T J)).
Qed.
Theorem front_price i j : signs i j -> front_cost 5 3 8 (196+i) j.
Proof.
 intros [U D].
 assert (S:0<rs) by (apply Z.ltb_lt;vm_compute;reflexivity).
 assert (X:0<=sizeR 5) by (unfold sizeR;apply Z.pow_nonneg;clear;lia).
 assert (L:10000<=lam2) by (clear;unfold lam2;lia).
 assert (B:2<=lam2) by (clear;unfold lam2;lia).
 assert (F:0<=lam2^Z.of_nat i) by (clear;apply Z.pow_nonneg;unfold lam2;lia).
 assert (G:forall j,0<=costR j) by (clear;intro;unfold costR;apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;unfold muL,lam2;lia]).
 pose proof (compare_up _ _ _ _ _ _ _ _ _ S Z.lt_0_1 X F (G (Nat.pred j)) (proj2 root196) (ratioR i) U) as H.
 pose proof (compare_down _ _ _ _ _ _ _ _ _ S Z.lt_0_1 X F (G j) (proj1 root196) (ratioR i) D) as J.
 exact (price_test 5 3 8 (196+i) j ltac:(clear;lia) half5 H J).
Qed.

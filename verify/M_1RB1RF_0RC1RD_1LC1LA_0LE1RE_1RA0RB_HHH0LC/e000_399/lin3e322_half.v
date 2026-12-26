From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e302_slope lin3e38_lvl lin3e20_zone lin3e305_transfer lin3e39_inst lin3e39_sz lin3e321_band lin3e305_room lin3e305_poly lin3e311_bounds lin3e42_fast lin3e40_w4.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma row_half l x p k :
 2<=l -> 1<=x -> 0<=p -> 0<=k<=l*x ->
 2*spread l*((l-1)*(64*x-18*p-17)+10*k)<=lamNext l*(2^16*x^4).
Proof.
 intros L X P K. pose proof (spread_size l L) as [U V].
 assert (D: (l-1)*(64*x-18*p-17)+10*k<=74*l*x) by nia.
 eapply Z.le_trans with (64*l^3*(74*l*x)).
 - eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[lia|exact D]|].
   apply Z.mul_le_mono_nonneg_r;[nia|lia].
 - replace (64*l^3*(74*l*x)) with (l^4*(4736*x)) by ring.
   apply Z.mul_le_mono_nonneg.
   + apply Z.pow_nonneg;lia.
   + unfold lamNext. replace (l^4) with ((l*l)^2) by ring.
     apply Z.pow_le_mono_l;unfold muL;nia.
   + lia.
   + assert (B:x^1<=x^4) by (apply Z.pow_le_mono_r;lia).
     rewrite Z.pow_1_r in B. lia.
Qed.
Local Opaque kapLv.
Theorem next_half ka i : (3<=ka)%nat -> kapT ka i<=row_scale ka i ->
 2*kapT ka (S i)<=row_scale ka (S i).
Proof.
 intros K H. unfold row_scale in *.
 change (2*kapLv (lamT i) (kapT ka i) (PL ka (S i)) <=
   lamNext (lamT i)*4^Z.of_nat (Pnx (PL ka (S i)))).
 rewrite quartic_size.
 pose proof (kapLv_form (lamT i) (kapT ka i) (PL ka (S i)) 0) as B.
 rewrite Z.mul_0_r, Z.add_0_r in B. rewrite B, Z.mul_assoc.
 pose proof (cost_all _ (regA_PL ka (S i) K)) as T.
 replace (0-4-CONL (PL ka (S i))) with
    (64*4^Z.of_nat (PL ka (S i))-18*Z.of_nat (PL ka (S i))-17) by lia.
 apply row_half;[apply lamT_ge|apply (Z.pow_le_mono_r 4 0);lia|lia|].
 exact (conj (kap_all _ _ K) H).
Qed.
Lemma transfer_half ka : (3<=ka)%nat -> kapT ka 0<=row_scale ka 0 ->
 2*kapT ka 1<=lamT 1*unit_size ka.
Proof. intros K H. exact (next_half ka 0 K H). Qed.
Lemma middle_half : 2*kapT 5 1<=lamT 1*unit_size 5.
Proof. exact (transfer_half 5 ltac:(lia) (proj2 (proj2 (proj2 start_limits)))). Qed.

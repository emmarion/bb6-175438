From L3 Require lin3e92_inv lin3h68_nine lin3i04_start lin3i09_toll lin3w08_root.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e309_factors lin3e547_product lin3e555_order lin3e573_order lin3e669_origin lin3e697_power lin3h15_e504_hist lin3e547_amount lin3h68_root.
Local Open Scope Z_scope.
Theorem line_toll_mark k C m : (7<=k)%nat -> (m<=C)%nat -> 0<=gainAt lam2 C m ->
 (32*lam2-29)*16336*base_power k<=gainAt lam2 C m*(3*(2^105*Yq k 20 5)) ->
 tollL (dP (lowD k 3))<=valueAt (lowD k 3) (@lin3h15_e504_hist.due true k 0%nat) C m.
Proof.
 intros K J G T. assert (K6:(6<=k)%nat) by lia. destruct (bottom_ready k K) as [V R].
 pose proof (lin3i09_toll.spec_mark k (k+5) (c2K k) (kap2K k) (lo2K k) (M2K k) false
   (k+5) (D02K k) (k+5) (k+6) 3 (@lin3h15_e504_hist.due true k 0%nat) C m (proj1 V) R J) as Q.
 apply Q. rewrite <-(initial_eqL true k).
 apply (lin3h68_nine.toll_squeeze k _ (2^105*Yq k 20 5) K G).
 - apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|]. apply Z.lt_le_incl. apply lin3e92_inv.Yq_pos;unfold lin3e92_inv.expOK;lia.
 - exact (proj1 (sizeStart k K6)).
 - exact T.
Qed.
Lemma half_odd a : (S (S (S (2*a)))/2=S a)%nat.
Proof. symmetry. apply (Nat.div_unique _ 2 _ 1);lia. Qed.
Lemma gain_odd a : gainAt lam2 (S (S (S (2*a)))) (S (S (S (2*a)))/2)=paired^Z.of_nat (S a)*lam2.
Proof.
 rewrite half_odd. unfold gainAt,paired. replace (S (S (S (2*a)))-S a)%nat with (S (S a)) by lia.
 rewrite (Nat2Z.inj_succ (S a)),Z.pow_succ_r by lia. rewrite Z.pow_mul_l. ring.
Qed.
Lemma paired_nn : 0<=paired. Proof. vm_compute. discriminate. Qed.
Theorem line_root_odd k a : (7<=k)%nat -> 64<=pK k -> 0<Yq k 17 4 ->
 increase (S (S (2*a)))*Yq k 17 4*lin3i04_start.N1<=lin3i04_start.N2*base_power k ->
 (32*lam2-29)*16336*base_power k<=paired^Z.of_nat (S a)*lam2*(3*(2^105*Yq k 20 5)) ->
 firstOverL true k (S (S (S (2*a)))) /\ rootFirstL true k (S (S (S (2*a)))).
Proof.
 intros K P64 Y L T. assert (K6:(6<=k)%nat) by lia.
 pose proof (lin3w08_root.line_sharp k _ K P64 Y L) as Lim.
 assert (G0:0<=paired^Z.of_nat (S a)*lam2) by (apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;exact paired_nn|vm_compute;discriminate]).
 assert (Ei:increase (S (S (S (2*a))))=paired^Z.of_nat (S a)*muL lam2).
 { replace (S (S (S (2*a)))) with (S (2*S a)) by lia. exact (proj2 (paid_pair (S a))). }
 assert (Lm:lam2<=muL lam2) by (vm_compute;discriminate).
 assert (Tl:vL lam2 (kap2K k) (tollL (upperP k))<=increase (S (S (S (2*a))))*startMassL true k).
 { apply (lin3h68_nine.toll_squeeze k _ (2^105*Yq k 20 5) K).
   - rewrite Ei. apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;exact paired_nn|vm_compute;discriminate].
   - apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|]. apply Z.lt_le_incl. apply lin3e92_inv.Yq_pos;unfold lin3e92_inv.expOK;lia.
   - exact (proj1 (sizeStart k K6)).
   - rewrite Ei. refine (Z.le_trans _ _ _ T _). apply Z.mul_le_mono_nonneg_r.
     + apply Z.mul_nonneg_nonneg;[lia|]. apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|]. apply Z.lt_le_incl. apply lin3e92_inv.Yq_pos;unfold lin3e92_inv.expOK;lia.
     + apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;exact paired_nn|exact Lm]. }
 destruct (full_afterL true k _ K Tl) as [_ N].
 pose proof (root_pinL true k _ K Lim N) as D.
 pose proof (root_dateL true k K) as O. rewrite D in O. split;[exact O|].
 left. cbv zeta. apply line_toll_mark;[exact K|apply Nat.div_le_upper_bound;lia|rewrite gain_odd;exact G0|rewrite gain_odd;exact T].
Qed.

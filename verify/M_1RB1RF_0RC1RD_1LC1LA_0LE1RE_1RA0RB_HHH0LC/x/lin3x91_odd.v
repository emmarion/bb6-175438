From L3 Require lin3i04_start lin3i09_toll lin3i20_start lin3w08_root lin3w24_rootg lin3w48_c_x23_rootl lin3x18_odd.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e309_factors lin3e547_product lin3e555_order lin3e573_order lin3e669_origin lin3e697_power lin3h15_e504_hist lin3h68_root.
Local Open Scope Z_scope.
Local Opaque startMass limitMass.
Lemma toll_mass_sharp k G : (7<=k)%nat -> 64<=pK k -> 0<=G ->
 lam2*2^37*16336*base_power k<=3*(G*(lin3i20_start.cL20*4096*Yq k 20 5)) ->
 vL lam2 (kap2K k) (tollL (upperP k))<=G*startMassL true k.
Proof.
 intros K P G0 T. assert (K6:(6<=k)%nat) by lia.
 pose proof (lin3w24_rootg.toll_mass k K) as U. destruct (lin3i20_start.sharp_start k K6 P) as [Sh Er]. rewrite Er in U.
 rewrite (mass_scale true k K6) in Sh. unfold seedFactor in Sh.
 assert (Bp:0<base_power k) by (unfold base_power;apply Z.pow_pos_nonneg;lia).
 exact (lin3w48_c_x23_rootl.sharp_arith _ _ _ _ _ lam2 Bp G0 ltac:(vm_compute;reflexivity) U Sh T).
Qed.
Theorem mark_toll_sharp k C m : (7<=k)%nat -> 64<=pK k -> (m<=C)%nat -> 0<=gainAt lam2 C m ->
 lam2*2^37*16336*base_power k<=3*(gainAt lam2 C m*(lin3i20_start.cL20*4096*Yq k 20 5)) ->
 tollL (dP (lowD k 3))<=valueAt (lowD k 3) (@lin3h15_e504_hist.due true k 0%nat) C m.
Proof.
 intros K P J G T. destruct (bottom_ready k K) as [V R].
 pose proof (lin3i09_toll.spec_mark k (k+5) (c2K k) (kap2K k) (lo2K k) (M2K k) false
   (k+5) (D02K k) (k+5) (k+6) 3 (@lin3h15_e504_hist.due true k 0%nat) C m (proj1 V) R J) as Q.
 apply Q. rewrite <-(initial_eqL true k). exact (toll_mass_sharp k _ K P G T).
Qed.
Theorem line_root_odd_sharp k a : (7<=k)%nat -> 64<=pK k -> 0<Yq k 17 4 -> 0<Yq k 20 5 ->
 increase (S (S (2*a)))*Yq k 17 4*lin3i04_start.N1<=lin3i04_start.N2*base_power k ->
 lam2*2^37*16336*base_power k<=3*(paired^Z.of_nat (S a)*lam2*(lin3i20_start.cL20*4096*Yq k 20 5)) ->
 firstOverL true k (S (S (S (2*a)))) /\ rootFirstL true k (S (S (S (2*a)))).
Proof.
 intros K P64 Y Y20 L T. pose proof (lin3w08_root.line_sharp k _ K P64 Y L) as Lim.
 assert (P0:0<=paired^Z.of_nat (S a)) by (apply Z.pow_nonneg;exact lin3x18_odd.paired_nn).
 assert (G0:0<=paired^Z.of_nat (S a)*lam2) by (apply Z.mul_nonneg_nonneg;[exact P0|vm_compute;discriminate]).
 assert (Ei:increase (S (S (S (2*a))))=paired^Z.of_nat (S a)*muL lam2).
 { replace (S (S (S (2*a)))) with (S (2*S a)) by lia. exact (proj2 (paid_pair (S a))). }
 assert (Lm:lam2<=muL lam2) by (vm_compute;discriminate).
 assert (Gm:paired^Z.of_nat (S a)*lam2<=paired^Z.of_nat (S a)*muL lam2) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (Cy:0<=lin3i20_start.cL20*4096*Yq k 20 5) by (apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|exact (Z.lt_le_incl _ _ Y20)]).
 assert (Tl:vL lam2 (kap2K k) (tollL (upperP k))<=increase (S (S (S (2*a))))*startMassL true k).
 { rewrite Ei. apply (toll_mass_sharp k _ K P64 (Z.le_trans _ _ _ G0 Gm)). refine (Z.le_trans _ _ _ T _).
   apply Z.mul_le_mono_nonneg_l;[discriminate|]. apply Z.mul_le_mono_nonneg_r;[exact Cy|exact Gm]. }
 destruct (full_afterL true k _ K Tl) as [_ N].
 pose proof (root_pinL true k _ K Lim N) as D.
 pose proof (root_dateL true k K) as O. rewrite D in O. split;[exact O|].
 left. cbv zeta. apply mark_toll_sharp;[exact K|exact P64|apply Nat.div_le_upper_bound;lia|rewrite lin3x18_odd.gain_odd;exact G0|rewrite lin3x18_odd.gain_odd;exact T].
Qed.

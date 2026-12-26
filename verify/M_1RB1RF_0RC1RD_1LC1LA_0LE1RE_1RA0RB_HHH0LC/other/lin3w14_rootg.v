From L3 Require lin3e223_place lin3e257_measured lin3e27_geo lin3e309_factors lin3e38_k2 lin3e38_sz lin3e504_hist lin3e547_product lin3e555_order lin3e573_order lin3e669_origin lin3e695_law lin3e83_law lin3e9_unit lin3h78_wide lin3i20_start lin3w13_rootg.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e27_geo lin3e38_sz lin3e38_k2 lin3e83_law lin3e223_place lin3e257_measured lin3e309_factors lin3e504_hist lin3e547_product lin3e555_order lin3e573_order lin3e669_origin lin3e9_unit.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent base_power pK root_power.
From L3 Require Import lin3i20_start lin3e547_product lin3e309_factors lin3w13_rootg lin3e695_law.
Local Open Scope Z_scope.
Local Opaque startMass limitMass root_power base_power kap2K pK AP lin3i04_start.N1 lin3i04_start.N2 cL20 lin3e38_fin.M2K due upperP vL capital lowD.
Lemma ap_mass k : (7<=k)%nat -> vL lam2 (kap2K k) (AP (upperP k))<8*lam2*root_power k.
Proof.
 intro K. pose proof (kap_tiny k K) as A. rewrite limit_form in A.
 pose proof (kap_nn k K) as B. pose proof (reg_row k K) as R.
 rewrite cap_form,(lin3h78_wide.ap_form _ R). pose proof (lin3e38_sz.A_big _ R) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 rewrite m2_form in A. rewrite rp_form.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as D.
 unfold lam2.
 revert A B D Big Na. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k)).
 clear. intros. lia.
Qed.
Theorem over_ap k C m : (7<=k)%nat -> 64<=pK k -> (m<=C)%nat ->
 lam2*2^35*base_power k<=gainAt lam2 C m*(cL20*4096*Yq k 20 5) ->
 AP (upperP k)<valueAt (lowD k 3) (due k 0%nat) C m.
Proof.
 intros K P J H. destruct (bottom_ready k K) as [V R]. destruct V as (D & _).
 assert (G0:0<=gainAt lam2 C m).
 { unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;vm_compute;discriminate. }
 pose proof (mass_mark (lowD k 3) (due k 0%nat) C m D J) as E. rewrite cap_row,mass_row,lam_row in E.
 pose proof (ap_mass k K) as U. rewrite cap_form in U.
 destruct (sharp_start k ltac:(lia) P) as [S Er]. rewrite Er in U.
 assert (B:0<base_power k) by (rewrite bp_form;apply Z.pow_pos_nonneg;lia).
 assert (M:8*lam2*(2^32*base_power k^16)<=gainAt lam2 C m*startMass k).
 { clear E U Er. set (I:=gainAt lam2 C m) in *. clearbody I. set (m0:=startMass k) in *. clearbody m0.
   set (y:=cL20*4096*Yq k 20 5) in *. clearbody y. set (x:=base_power k) in *. clearbody x.
   assert (P15:0<x^15) by (apply Z.pow_pos_nonneg;lia).
   apply (proj2 (Z.mul_le_mono_pos_r _ _ x B)).
   pose proof (Z.mul_le_mono_nonneg_r _ _ (x^15*x) (Z.lt_le_incl _ _ (Z.mul_pos_pos _ _ P15 B)) H) as H1.
   pose proof (Z.mul_le_mono_nonneg_l _ _ _ G0 S) as S1.
   replace (I*(y*x^16)) with (I*y*(x^15*x)) in S1 by ring.
   replace (8*lam2*(2^32*x^16)*x) with (lam2*2^35*x*(x^15*x)) by ring.
   replace (I*m0*x) with (I*(m0*x)) by ring. lia. }
 revert E U M. generalize (gainAt lam2 C m*startMass k) (8*lam2*(2^32*base_power k^16)) (valueAt (lowD k 3) (due k 0%nat) C m) (AP (upperP k)) (kap2K k).
 clear. intros. lia.
Qed.
Theorem first_ap k C : (7<=k)%nat -> 64<=pK k -> (C mod 2=1)%nat ->
 lam2*2^35*base_power k<=gainAt lam2 C (C/2)*(cL20*4096*Yq k 20 5) -> rootFirst k C.
Proof.
 intros K P Od H. right. split;[exact Od|].
 exact (over_ap k C (C/2) K P ltac:(apply Nat.Div0.div_le_upper_bound;lia) H).
Qed.

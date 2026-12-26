From L3 Require lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e27_geo lin3e309_factors lin3e318_ratio lin3e38_k2 lin3e38_sz lin3e504_hist lin3e547_product lin3e555_order lin3e573_order lin3e659_bound lin3e663_drift lin3e669_origin lin3e671_law lin3e695_law lin3e83_law lin3e9_unit lin3h78_wide lin3i20_start lin3w13_rootg lin3w14_stop.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e659_bound lin3e663_drift lin3e27_geo lin3e38_sz lin3e38_k2 lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e309_factors lin3e504_hist lin3e547_product lin3e555_order lin3e573_order lin3e669_origin lin3e9_unit lin3e671_law.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent base_power pK root_power.
From L3 Require Import lin3i20_start lin3e547_product lin3e309_factors lin3w13_rootg lin3e695_law.
Local Open Scope Z_scope.
Local Opaque startMass limitMass root_power base_power kap2K pK AP lin3i04_start.N1 lin3i04_start.N2 cL20 lin3e38_fin.M2K due upperP vL capital lowD tollL.
Lemma toll_mass k : (7<=k)%nat -> 3*vL lam2 (kap2K k) (tollL (upperP k))<32*lam2*root_power k.
Proof.
 intro K. pose proof (kap_tiny k K) as A. rewrite limit_form in A.
 pose proof (kap_nn k K) as B. pose proof (reg_row k K) as R.
 rewrite cap_form. pose proof (lin3h78_wide.toll_form _ R) as Tf. pose proof (lin3e38_sz.A_big _ R) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 rewrite m2_form in A. rewrite rp_form.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as D.
 unfold lam2.
 revert A B D Big Na Tf. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k)) (tollL (upperP k)).
 clear. intros. lia.
Qed.
Theorem over_toll k C m : (7<=k)%nat -> 64<=pK k -> (m<=C)%nat ->
 lam2*2^37*base_power k<=3*(gainAt lam2 C m*(cL20*4096*Yq k 20 5)) ->
 tollL (upperP k)<=valueAt (lowD k 3) (due k 0%nat) C m.
Proof.
 intros K P J H. destruct (bottom_ready k K) as [V R]. destruct V as (D & _).
 assert (G0:0<=gainAt lam2 C m).
 { unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;vm_compute;discriminate. }
 pose proof (mass_mark (lowD k 3) (due k 0%nat) C m D J) as E. rewrite cap_row,mass_row,lam_row in E.
 pose proof (toll_mass k K) as U. rewrite cap_form in U.
 destruct (sharp_start k ltac:(lia) P) as [S Er]. rewrite Er in U.
 assert (B:0<base_power k) by (rewrite bp_form;apply Z.pow_pos_nonneg;lia).
 assert (M:32*lam2*(2^32*base_power k^16)<=3*(gainAt lam2 C m*startMass k)).
 { clear E U Er. set (I:=gainAt lam2 C m) in *. clearbody I. set (m0:=startMass k) in *. clearbody m0.
   set (y:=cL20*4096*Yq k 20 5) in *. clearbody y. set (x:=base_power k) in *. clearbody x.
   assert (P15:0<x^15) by (apply Z.pow_pos_nonneg;lia).
   apply (proj2 (Z.mul_le_mono_pos_r _ _ x B)).
   pose proof (Z.mul_le_mono_nonneg_r _ _ (x^15*x) (Z.lt_le_incl _ _ (Z.mul_pos_pos _ _ P15 B)) H) as H1.
   pose proof (Z.mul_le_mono_nonneg_l _ _ _ G0 S) as S1.
   replace (I*(y*x^16)) with (I*y*(x^15*x)) in S1 by ring.
   replace (32*lam2*(2^32*x^16)*x) with (lam2*2^37*x*(x^15*x)) by ring.
   replace (3*(I*m0)*x) with (3*(I*(m0*x))) by ring. lia. }
 revert E U M. generalize (gainAt lam2 C m*startMass k) (32*lam2*(2^32*base_power k^16)) (valueAt (lowD k 3) (due k 0%nat) C m) (tollL (upperP k)) (kap2K k).
 clear. intros. lia.
Qed.
Theorem paid_odd k : let C:=lin3e671_law.rootDate k in (7<=k)%nat -> (C mod 2=1)%nat ->
 tollL (upperP k)<=valueAt (lowD k 3) (due k 0%nat) C (C/2) -> rootFirst k C /\ ~lin3w14_stop.tightRoot k.
Proof.
 intros C K Od H. destruct (bottom_ready k K) as [V _].
 pose proof (lin3e318_ratio.toll_ratio _ (reg_row k K)) as TR. cbv zeta in TR. destruct TR as (_ & _ & Rr & _).
 pose proof (Nat.div_mod_eq C 2) as Dv.
 assert (A:AP (upperP k)<valueAt (lowD k 3) (due k 0%nat) C (C/2)) by lia.
 split;[right;exact (conj Od A)|].
 destruct (lin3e663_drift.reached_bar (lowD k 3) (due k 0%nat) C (C/2) (le_n _) A) as [_ Le].
 assert (M:markerAt 2 C=(C/2+1)%nat).
 { unfold markerAt. cbn [Nat.eqb]. symmetry. apply (Nat.div_unique _ _ _ 0%nat);lia. }
 intros [[_ E]|[Lt E]];fold C in E;rewrite M in E;[lia|].
 fold C in Lt. replace (wideMarker (lowD k 3) (due k 0%nat) C) with (C/2)%nat in Lt by lia. lia.
Qed.

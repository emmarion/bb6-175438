From L3 Require lin3e223_place lin3e257_measured lin3e259_index lin3e27_geo lin3e309_factors lin3e318_ratio lin3e38_k2 lin3e504_hist lin3e555_order lin3e570_row lin3e573_order lin3e669_origin lin3e695_law lin3e696_last lin3e83_law lin3e9_unit lin3h78_wide lin3i04_start lin3i20_start lin3w13_rootg lin3w22_mid lin3w24_rootg.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e83_law lin3e223_place lin3e257_measured lin3e259_index lin3e309_factors lin3e504_hist lin3e555_order lin3e573_order lin3e669_origin lin3e696_last lin3e9_unit.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent base_power pK root_power.
From L3 Require Import lin3i04_start lin3i20_start lin3e309_factors lin3w13_rootg lin3e570_row lin3e695_law.
Local Open Scope Z_scope.
Local Opaque lin3e547_product.startMass lin3e547_product.limitMass root_power base_power kap2K pK AP N1 N2 cL20 lin3e38_fin.M2K due upperP vL capital lowD lin3e227_upper.tollL.
Theorem under_ap_sharp k C m : (7<=k)%nat -> 64<=pK k -> (m<=C)%nat ->
 (1000*gainAt lam2 C m+31999)*Yq k 20 5*N1<=31999*(N2*base_power k) ->
 valueAt (lowD k 3) (due k 0%nat) C m<=AP (upperP k).
Proof.
 intros K P J H. destruct (bottom_ready k K) as [V R]. destruct V as (D & _).
 pose proof (lin3w22_mid.part_mass k _ 1000 31999 K P (lin3w22_mid.gain_nn C m) ltac:(lia) ltac:(lia) H) as M. rewrite <-Z.mul_assoc in M.
 pose proof (mass_mark (lowD k 3) (due k 0%nat) C m D J) as E. rewrite lin3w13_rootg.cap_row,lin3w13_rootg.mass_row,lin3w13_rootg.lam_row in E. rewrite <-E in M. clear E H.
 pose proof (lin3w13_rootg.kap_tiny k K) as A. rewrite lin3w13_rootg.limit_form in A,M. pose proof (lin3w13_rootg.kap_nn k K) as B.
 rewrite (lin3h78_wide.ap_form _ (lin3w13_rootg.reg_row k K)).
 pose proof (lin3w22_mid.upper_big k K) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 change (2^20) with 1048576 in Big. rewrite lin3w13_rootg.m2_form in A,M.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as Dv.
 revert A B M Dv Big Na. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k))
  (valueAt (lowD k 3) (due k 0%nat) C m). clear. intros. lia.
Qed.
Theorem not_first k C : (7<=k)%nat -> valueAt (lowD k 3) (due k 0%nat) C (C/2)<=AP (upperP k) -> ~lin3e695_law.rootFirst k C.
Proof.
 intros K H. pose proof (lin3e318_ratio.toll_ratio _ (lin3w13_rootg.reg_row k K)) as TR. cbv zeta in TR. destruct TR as (_ & _ & Rr & _).
 assert (E:lin3e570_row.rowPrice (lowD k 3) (due k 0%nat) C=valueAt (lowD k 3) (due k 0%nat) C (C/2)) by reflexivity.
 unfold lin3e695_law.rootFirst. cbv zeta. rewrite lin3w13_rootg.dp_row. intro T.
 change (lin3e504_hist.due k 0) with (due k 0%nat) in T. rewrite E in T. destruct T as [T|[_ T]];lia.
Qed.
Theorem full_toll k C : (7<=k)%nat -> 64<=pK k ->
 lam2*2^37*base_power k<=3*(gainAt lam2 C (lin3e259_index.markerAt 2 C)*(cL20*4096*Yq k 20 5)) -> lin3e696_last.rootFull k C.
Proof.
 intros K P H. unfold lin3e696_last.rootFull. cbv zeta. rewrite lin3w13_rootg.dp_row.
 refine (lin3w24_rootg.over_toll k C _ K P _ H).
 unfold lin3e259_index.markerAt. pose proof (Nat.Div0.mul_div_le (C+1) 2). pose proof (Nat.div_mod_eq C 2). lia.
Qed.

From L3 Require lin3e223_place lin3e257_measured lin3e259_index lin3e27_geo lin3e309_factors lin3e38_k2 lin3e504_hist lin3e547_product lin3e555_order lin3e573_order lin3e669_origin lin3e671_law lin3e83_law lin3i04_start lin3i20_start lin3w13_rootg lin3w22_mid lin3w43_level.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e83_law lin3e223_place lin3e257_measured lin3e259_index lin3e309_factors lin3e504_hist lin3e547_product lin3e555_order lin3e573_order lin3e669_origin lin3e671_law.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent base_power pK root_power.
From L3 Require Import lin3i04_start lin3i20_start lin3e547_product lin3e309_factors lin3w13_rootg.
Local Open Scope Z_scope.
Local Opaque startMass limitMass root_power base_power kap2K pK lin3e9_unit.AP N1 N2 cL20 lin3e38_fin.M2K due upperP vL capital lowD.
Theorem contact_over k C m : (7<=k)%nat -> 64<=pK k -> (m<=C)%nat ->
 301*lam2*2^32*base_power k<=150*(gainAt lam2 C m*(cL20*4096*Yq k 20 5)) ->
 8*4^Z.of_nat (upperP k)+3*Z.of_nat (upperP k)+12<=12*Z.of_nat (upperP k)+16+4*valueAt (lowD k 3) (due k 0%nat) C m.
Proof.
 intros K P J H. destruct (bottom_ready k K) as [V R]. destruct V as (D & _). pose proof (lin3w22_mid.gain_nn C m) as G0.
 pose proof (mass_mark (lowD k 3) (due k 0%nat) C m D J) as E. rewrite cap_row,mass_row,lam_row in E.
 destruct (sharp_start k ltac:(lia) P) as [S Er]. rewrite rp_form in Er.
 assert (B:0<base_power k) by (rewrite bp_form;apply Z.pow_pos_nonneg;lia).
 assert (M:301*lam2*(2^32*base_power k^16)<=150*(gainAt lam2 C m*startMass k)).
 { clear E Er. set (I:=gainAt lam2 C m) in *. clearbody I. set (m0:=startMass k) in *. clearbody m0.
   set (y:=cL20*4096*Yq k 20 5) in *. clearbody y. set (x:=base_power k) in *. clearbody x.
   assert (P15:0<x^15) by (apply Z.pow_pos_nonneg;lia).
   apply (proj2 (Z.mul_le_mono_pos_r _ _ x B)).
   pose proof (Z.mul_le_mono_nonneg_r _ _ (x^15*x) (Z.lt_le_incl _ _ (Z.mul_pos_pos _ _ P15 B)) H) as H1.
   pose proof (Z.mul_le_mono_nonneg_l _ _ _ G0 S) as S1.
   replace (I*(y*x^16)) with (I*y*(x^15*x)) in S1 by ring.
   replace (301*lam2*(2^32*x^16)*x) with (301*lam2*2^32*x*(x^15*x)) by ring.
   replace (150*(I*m0)*x) with (150*(I*(m0*x))) by ring.
   replace (150*(I*y)*(x^15*x)) with (150*(I*y*(x^15*x))) in H1 by ring. lia. }
 rewrite <-Er,<-E in M. clear E H S Er.
 pose proof (kap_tiny k K) as A. rewrite limit_form in A. pose proof (kap_nn k K) as Bk.
 pose proof (lin3w22_mid.upper_big k K) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 change (2^20) with 1048576 in Big. rewrite m2_form in A.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as Dv. unfold lam2 in M.
 revert A Bk M Dv Big Na. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k))
  (valueAt (lowD k 3) (due k 0%nat) C m). clear. intros. lia.
Qed.
Theorem contact_under k C m : (7<=k)%nat -> 64<=pK k -> (m<=C)%nat ->
 (1000*gainAt lam2 C m+15999)*Yq k 20 5*N1<=15999*(N2*base_power k) ->
 12*Z.of_nat (upperP k)+16+4*valueAt (lowD k 3) (due k 0%nat) C m<=16*4^Z.of_nat (upperP k).
Proof.
 intros K P J H. destruct (bottom_ready k K) as [V R]. destruct V as (D & _).
 pose proof (lin3w22_mid.part_mass k _ 1000 15999 K P (lin3w22_mid.gain_nn C m) ltac:(lia) ltac:(lia) H) as M. rewrite <-Z.mul_assoc in M.
 pose proof (mass_mark (lowD k 3) (due k 0%nat) C m D J) as E. rewrite cap_row,mass_row,lam_row in E. rewrite <-E in M. clear E H.
 pose proof (kap_tiny k K) as A. rewrite limit_form in A,M. pose proof (kap_nn k K) as B.
 pose proof (lin3w22_mid.upper_big k K) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 change (2^20) with 1048576 in Big. rewrite m2_form in A,M.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as Dv.
 revert A B M Dv Big Na. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k))
  (valueAt (lowD k 3) (due k 0%nat) C m). clear. intros. lia.
Qed.
Theorem high_root k : let C:=lin3e671_law.rootDate k in let G:=gainAt lam2 C (lin3e259_index.markerAt 2 C) in
 (7<=k)%nat -> 64<=pK k ->
 (1000*G+15999)*Yq k 20 5*N1<=15999*(N2*base_power k) ->
 301*lam2*2^32*base_power k<=150*(G*(cL20*4096*Yq k 20 5)) ->
 lin3w43_level.highBand k.
Proof.
 intros C G K P U O.
 assert (J:(lin3e259_index.markerAt 2 C<=C)%nat).
 { unfold lin3e259_index.markerAt. pose proof (Nat.Div0.mul_div_le (C+1) 2). pose proof (Nat.div_mod_eq C 2). lia. }
 split;[exact (contact_over k C _ K P J O)|exact (contact_under k C _ K P J U)].
Qed.

From L3 Require lin3e259_index lin3e38_fin lin3e41_tow lin3e671_law lin3e772_index lin3e9_unit lin3w13_rootg lin3w22_mid lin3w43_contact lin3w43_level lin3x05_guard.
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
(* lin3xh1_contact (written by work/lin3xh1/mkroot.py): the number test of the band 120..330: lin3w43_contact.high_root with 21999 for 15999. *)
Definition highW k : Prop := let A:=lin3e772_index.chargeAt (lin3e41_tow.dP (lowD k 3)) (lin3x05_guard.contact k) in let P:=lin3e41_tow.dP (lowD k 3) in
 (8*4^Z.of_nat P+3*Z.of_nat P+12<=A /\ A<=22*4^Z.of_nat P)%Z.
Theorem contact_w k C m : (7<=k)%nat -> 64<=pK k -> (m<=C)%nat ->
 (1000*gainAt lam2 C m+21999)*Yq k 20 5*N1<=21999*(N2*base_power k) ->
 12*Z.of_nat (upperP k)+16+4*valueAt (lowD k 3) (due k 0%nat) C m<=22*4^Z.of_nat (upperP k).
Proof.
 intros K P J H. destruct (bottom_ready k K) as [V R]. destruct V as (D & _).
 pose proof (lin3w22_mid.part_mass k _ 1000 21999 K P (lin3w22_mid.gain_nn C m) ltac:(lia) ltac:(lia) H) as M. rewrite <-Z.mul_assoc in M.
 pose proof (mass_mark (lowD k 3) (due k 0%nat) C m D J) as E. rewrite cap_row,mass_row,lam_row in E. rewrite <-E in M. clear E H.
 pose proof (kap_tiny k K) as A. rewrite limit_form in A,M. pose proof (kap_nn k K) as B.
 pose proof (lin3w22_mid.upper_big k K) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 change (2^20) with 1048576 in Big. rewrite m2_form in A,M.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as Dv.
 revert A B M Dv Big Na. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k))
  (valueAt (lowD k 3) (due k 0%nat) C m). clear. intros. lia.
Qed.
Theorem high_root_w k : let C:=lin3e671_law.rootDate k in let G:=gainAt lam2 C (lin3e259_index.markerAt 2 C) in
 (7<=k)%nat -> 64<=pK k ->
 (1000*G+21999)*Yq k 20 5*N1<=21999*(N2*base_power k) ->
 301*lam2*2^32*base_power k<=150*(G*(cL20*4096*Yq k 20 5)) ->
 highW k.
Proof.
 intros C G K P U O.
 assert (J:(lin3e259_index.markerAt 2 C<=C)%nat).
 { unfold lin3e259_index.markerAt. pose proof (Nat.Div0.mul_div_le (C+1) 2). pose proof (Nat.div_mod_eq C 2). lia. }
 split;[exact (lin3w43_contact.contact_over k C _ K P J O)|exact (contact_w k C _ K P J U)].
Qed.

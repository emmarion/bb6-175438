(* 4 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require Import e184_to_e227_upper e229_to_e549_four e232_to_e493_land e246_to_h10_exit e290_to_e549_weight e305_to_e311_small
 e305_to_e568_ratio e309_factors_to_numbers e30_to_e40_chk e343_to_e695_law e39_to_e523_paid e39_to_w08_pow e437_to_e566_core e445_to_i49_final
 e491_to_e706_join e516_to_e715_compare e547_to_h17_limit e549_to_i12_two e554_to_e698_cut e565_to_exv_law e83_to_e89_tokj e92_to_e509_factor.
From L3 Require lin3e697_block.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e697_power.
Import lin3e27_geo lin3e83_law lin3e259_index lin3e309_factors lin3e547_product.
Local Opaque startMass limitMass root_power lin3h17_e546_gate.rootLimit pK lin3e35_kap.P0K Z.pow.
Definition paired := muL lam2*lam2.
Lemma paid_pair a :
 increase (2*a)=paired^Z.of_nat a /\
 increase (S (2*a))=paired^Z.of_nat a * muL lam2.
Proof.
 assert (J:markerAt 2 (2*a)=a).
 { unfold markerAt. pose proof (Nat.div_mod (2*a+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (2*a+1) 2 ltac:(lia)). lia. }
 assert (H:markerAt 2 (S (2*a))=S a).
 { unfold markerAt. pose proof (Nat.div_mod (S (2*a)+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S (2*a)+1) 2 ltac:(lia)). lia. }
 unfold increase,paired. rewrite J,H. cbv zeta.
 replace (2*a-a)%nat with a by lia. replace (S (2*a)-S a)%nat with a by lia.
 rewrite Z.pow_mul_l,Nat2Z.inj_succ,Z.pow_succ_r by lia. split;ring.
Qed.
Lemma exponent_window k C x y :
 0<=pK k -> 0<=x -> 0<=y ->
 x+207+2*Z.of_nat k<=31+pK k -> 41+pK k<=y+199+2*Z.of_nat k ->
 increase C<=2^x -> 2^y<=increase (S C) ->
 increase C*2^(207+2*Z.of_nat k)<=2^31*base_power k /\
 2^41*base_power k<=increase (S C)*2^(199+2*Z.of_nat k).
Proof.
 intros P X Y A B U V. unfold base_power. split.
 - refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_r _ _ _ (Z.pow_nonneg 2 _ ltac:(lia)) U) _).
   rewrite <-!Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
 - refine (Z.le_trans _ _ _ _ (Z.mul_le_mono_nonneg_r _ _ _ (Z.pow_nonneg 2 _ ltac:(lia)) V)).
   rewrite <-!Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
End lin3e697_power.

Module lin3e697_pair.
Import lin3e27_geo lin3e697_power lin3e697_block lin3e92_crossz lin3e83_law.
Lemma scale_seven : pK 7=125607.
Proof. rewrite pK_l. vm_compute. reflexivity. Qed.
Lemma paired_upper : paired^1695<=2^125402.
Proof.
 refine (block_up paired 60 15 28 4439 1110 _ _ _ _ _ _ _ _);
   vm_compute;discriminate.
Qed.
Lemma paired_lower : 2^125438<=paired^1695*muL lam2.
Proof.
 refine (block_down paired 58 13 29 4291 999 (muL lam2) _ _ _ _ _ _ _ _);
   vm_compute;discriminate.
Qed.
End lin3e697_pair.

Module lin3e698_toll.
Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e39_inst lin3e41_tow lin3e227_upper lin3e305_room lin3e311_kappa lin3e549_second lin3e549_normal
 lin3e550_gain lin3e550_scale lin3e555_order lin3e523_paid lin3e524_update lin3e530_ledger lin3e437_six lin3e554_source lin3e566_law lin3e570_row
 lin3e595_mass.
Local Opaque basePrice row_scale lin3e309_factors.base_power lin3e309_factors.root_power lin3e547_product.startMass lin3e83_law.pK lam3
 lin3e302_pure.factor initialUpper.
Lemma toll_bound P l a :
 RegSz P -> 2<=l -> a<=l*4^Z.of_nat P ->
 vL l a (tollL P)<=16*(l*4^Z.of_nat P).
Proof.
 intros R L A. unfold vL,tollL. rewrite (UK_R _ R).
 pose proof (L_A _ R). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)).
 nia.
Qed.
End lin3e698_toll.

Module lin3e698_second.
Import lin3e39_inst lin3e41_tow lin3e83_law lin3e227_upper lin3e549_normal lin3e555_order lin3e318_three lin3e437_six lin3e554_source lin3e566_law
 lin3e570_row lin3e596_price lin3e653_start lin3e695_turn lin3e697_pair lin3e698_cut lin3e698_toll.
Local Opaque lin3e549_second.basePrice lin3e305_room.row_scale lin3e309_factors.base_power lin3e309_factors.root_power lin3e547_product.startMass pK
 lam3 lin3e302_pure.factor horizonX accepts initialUpper.
Lemma toll_over k u :
 (6<=k)%nat ->
 tollL (dP (secondD k))<=rowPrice (secondD k) (initialUpper k) u ->
 ~accepts k u.
Proof.
 intros K T U. destruct (middle_rapid k (k+7) (k+8) 3 ltac:(lia)) as (_ & _ & _ & A & B & _).
 assert (R:rowPrice (secondD k) (initialUpper k) u<=dM (secondD k)).
 { unfold rowPrice. rewrite scale3_here,offset3_here.
   exact (proj2 (regular_prices k u (u/2) ltac:(lia)) U). }
 exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ B (Z.le_trans _ _ _ T (Z.le_trans _ _ _ R A)))).
Qed.
End lin3e698_second.

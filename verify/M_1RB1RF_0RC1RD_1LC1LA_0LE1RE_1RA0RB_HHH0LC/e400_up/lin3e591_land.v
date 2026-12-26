From L3 Require lin3e15_cross lin3e15_ucls lin3e267_landing lin3e27_geo lin3e35_kap lin3e38_lvk lin3e38_sz lin3e39_inst lin3e40_reg lin3e40_x lin3e41_tow lin3e555_order lin3e573_order lin3e579_res lin3e579_speed lin3e579_sync lin3e584_plan lin3e584_row lin3e585_age lin3e585_origin lin3e585_unit lin3e586_gain lin3e9_inv lin3e9_unit.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e41_tow lin3e573_order lin3e15_ucls lin3e579_speed lin3e579_res lin3e579_sync lin3e267_landing lin3e35_kap lin3e40_x lin3e584_row lin3e584_plan lin3e585_unit lin3e585_origin lin3e585_age lin3e555_order lin3e586_gain lin3e9_unit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lamT kapT cT lin3e38_lvl.PL mZ P0K.
From L3 Require Import lin3e38_sz lin3e40_reg lin3e38_lvk lin3e15_cross.
Local Open Scope Z_scope.
Lemma profile_class z : ClsD (rowClass z).
Proof.
 destruct z;apply clsX_D;[right;left|left];reflexivity.
Qed.
Lemma marker_mod4 k z u j :
 (60<=k)%nat -> (z<=k)%nat -> startDigits k z -> (j<=u)%nat ->
 valueAt (profile k z) (amount k z) u j mod 4=3.
Proof.
 intros K H V L. set (i:=rowIndex z). set (d:=profile k z). set (r:=amount k z).
 assert (B:(2*S 0<=PbK k)%nat) by (pose proof (bound5 k ltac:(lia));lia).
 rewrite <-(cT_mod4 k ltac:(lia) (S i)).
 apply (cancel_value d _ 0 _ (scale_even (S i))).
 - unfold capital,vL. rewrite Z.add_comm. exact (res_tower k 0 (S i) ltac:(lia) B).
 - rewrite mass_mark by (exact (proj1 (profile_ok _ _ K H)) || exact L).
   unfold gainAt. rewrite <-Z.mul_assoc.
   assert (U:(1<=speed (S i)*(u-j)+digits i)%nat).
   { (apply Nat.le_trans with (m:=digits i);[unfold digits,speed;pose proof (Nat.pow_nonzero 2 (S i) ltac:(lia));lia|apply Nat.le_add_l]). }
   pose proof (proj2 (scaled_width 0 _ (S i) _ (u-j) V) U) as A.
   change ((dlam d^Z.of_nat (u-j)*capital d r) mod mZ 0=0) in A.
   rewrite Z.mul_mod,A,Z.mul_0_r,Zmod_0_l by (pose proof (mZ_pos 0);lia). reflexivity.
Qed.
Lemma land_range P cl r :
 RegSz P -> ClsD cl -> Z.of_N (RloG cl P)<=r<=ceiling P ->
 RangeZG cl P r.
Proof.
 intros R [C U] [L B].
 pose proof (proj1 R) as H. pose proof (uOK_ub cl (proj1 C)).
 pose proof (A_big P R). pose proof (L_A P R). pose proof (p4_lin P ltac:(lia)).
 unfold ceiling in B. unfold RangeZG.
 rewrite (AP_R P R),Nat2Z.inj_succ,Z.pow_succ_r by lia. unfold RloG in *. lia.
Qed.
Lemma corrected_land P cl h X r :
 RegSz P -> ClsD cl -> Z.of_N (RloG cl P)<=r<=ceiling P ->
 r mod 4=3 -> r mod mZ h=(AP P+3-X) mod mZ h ->
 WokG X cl P h 3=true -> LandG cl P (Z.to_N r).
Proof.
 intros R C B D E W. apply (WokG_land cl P h (r mod mZ h)).
 - destruct (residue_diff _ _ _ (mZ_pos h) E) as [q Q].
   unfold WokG in *. rewrite mod_mZ_4,D. change (3 mod 4) with 3 in W.
   replace (AP P+uD cl-(r mod mZ h-3)) with
     (X+uD cl-(3-3)+(r/mZ h-q)*mZ h).
   + rewrite Z_mod_plus_full. exact W.
   + pose proof (Z.div_mod r (mZ h) ltac:(pose proof (mZ_pos h);lia)).
     rewrite Z.mul_sub_distr_r,(Z.mul_comm (r/mZ h)). lia.
 - rewrite Z2N.id by lia. reflexivity.
 - rewrite Z2N.id by lia. exact (land_range P cl r R C B).
Qed.

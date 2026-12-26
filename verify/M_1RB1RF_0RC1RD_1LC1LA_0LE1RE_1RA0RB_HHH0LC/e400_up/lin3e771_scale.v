From Coq Require Import Arith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3s7_blk.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e38_sz lin3e35_kap lin3e768_charge lin3e35_hcr lin3e227_upper lin3e530_ledger lin3e523_paid lin3e524_update lin3e41_tow lin3e570_row.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma first_floor P x :
 RegSz P -> (4^Z.of_nat P-(12*Z.of_nat P+16))/4 < x ->
 4^Z.of_nat P<=8*x.
Proof.
 intros [L _] E.
 pose proof (pow4_L P) as A. rewrite Nat2Z.inj_succ,Z.pow_succ_r in A by lia.
 destruct P as [|[|n]];try lia.
 pose proof (LpN_lin n). rewrite !LpN_S in A. lia.
Qed.
Lemma marker_gain l h :
 16<=l -> (8<=h)%nat ->
 32*l^Z.of_nat h <= muL l^Z.of_nat (h/2)*l^Z.of_nat (h-h/2).
Proof.
 intros L H.
 pose proof (Nat.Div0.mul_div_le h 2). pose proof (Nat.div_mod h 2 ltac:(lia)). pose proof (Nat.mod_upper_bound h 2 ltac:(lia)).
 assert (D:Z.of_nat (h/2)+Z.of_nat (h-h/2)=Z.of_nat h) by lia.
 replace (l^Z.of_nat h) with (l^Z.of_nat (h/2)*l^Z.of_nat (h-h/2))
   by (rewrite <-Z.pow_add_r,D by lia;reflexivity).
 rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
 transitivity ((3*l)^Z.of_nat (h/2)).
 - rewrite Z.pow_mul_l. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
   transitivity (3^4);[lia|apply Z.pow_le_mono_r;lia].
 - apply Z.pow_le_mono_l. unfold muL. lia.
Qed.
Lemma charged_visit d b h :
 let P:=dP d in let L:=dlam d in let K:=dkap d in
 RegSz P -> 16<=L -> K<=L*4^Z.of_nat P -> (8<=h)%nat ->
 7*(L-1)*4^Z.of_nat P<=16*vL L K (rowIn d b h) ->
 tollL P<=rowPrice d b h.
Proof.
 intros P L K R A B H U.
 apply (enough_charge P L K _ R A B).
 unfold rowPrice,rowIn,passAt,inputAt in U |- *. fold L K in U |- *.
 pose proof (Nat.Div0.mul_div_le h 2).
 rewrite exit_mass by lia. rewrite !scaled_mass. rewrite scaled_mass in U.
 assert (Pos:0<=vL L K b).
 { pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)).
   pose proof (Z.pow_pos_nonneg L (Z.of_nat h) ltac:(lia) ltac:(lia)). nia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ Pos (marker_gain L h A H)) as M.
 rewrite !Z.mul_assoc in U |- *. lia.
Qed.

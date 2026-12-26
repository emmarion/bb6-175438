From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e35_kap lin3e35_hcr lin3e38_sz lin3e27_merge lin3e28_merge lin3e41_tow lin3e702_origin.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque AP KR.
Definition shiftedPrice P x :=
 let X:=4^Z.of_nat P in 16*X+100<4*x /\ 12*Z.of_nat P+16+4*x<=22*X.
Lemma under_AP P x : RegSz P -> shiftedPrice P x -> x<=AP P.
Proof.
 intros S0 [L H]. rewrite (AP_R P S0). pose proof (pow4_L P) as F.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in F by lia.
 pose proof (LpN_lin P). pose proof (proj1 S0). lia.
Qed.
Definition lowOrigin P := 2*4^Z.of_nat (S P)-(KR P+Cw (S P) false)+Z.of_N (6*LpN P-6).
Lemma low_band P x : RegSz P -> shiftedPrice P x ->
 0<=lowOrigin P+4*x<=6*4^Z.of_nat P.
Proof.
 intros S0 [L H]. unfold lowOrigin. pose proof (D0_R P S0).
 rewrite origin_shift,!Nat2Z.inj_succ,!Z.pow_succ_r by lia.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in H0 by lia. lia.
Qed.
Lemma window_size ent P k h w : mwin ent P k h w=true -> (h<=P)%nat.
Proof.
 unfold mwin. cbv zeta. intro W.
 repeat match goal with H:(_ && _)%bool=true |- _ => apply Bool.andb_true_iff in H as [? ?] end.
 repeat match goal with H:Nat.leb _ _=true |- _ => apply Nat.leb_le in H end. lia.
Qed.
Theorem shifted_window d :
 let P:=dP d in let h:=dh d in
 LvD d ->
 mwin (dent d) P (dk0 d) h (Z.to_N ((lowOrigin P+4*dc d) mod 4^Z.of_nat (S (S h))))=true.
Proof.
 intros P h (_ & _ & _ & _ & _ & _ & E & W & _). fold P h in E,W.
 pose proof (window_size _ _ _ _ _ W) as U.
 replace (lowOrigin P+4*dc d)
 with (dD0 d+4*dc d+(-4^Z.of_nat (P-h))*4^Z.of_nat (S (S h))).
 - rewrite Z.mod_add by (apply Z.pow_nonzero;lia). exact W.
 - rewrite Z.mul_opp_l, <-Z.pow_add_r by lia.
   replace (Z.of_nat (P-h)+Z.of_nat (S (S h))) with (Z.of_nat (S (S P))) by lia.
   unfold lowOrigin. rewrite E,origin_shift. ring.
Qed.

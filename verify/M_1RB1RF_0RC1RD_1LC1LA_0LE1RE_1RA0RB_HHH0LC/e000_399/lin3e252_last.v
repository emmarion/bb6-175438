From Coq Require Import Znumtheory Zpow_facts.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_fresh lin3e252_poly lin3e92_crossz lin3e40_l3 lin3e39_inst lin3e243_affine lin3e244_cap lin3e229_last.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma last4_eq ka r n x xs y :
 let k:=kap3K ka in let m:=length xs in
 aligned3 ka (shift3 ka (S m+n) r) (freshL (x::xs) y) ->
 vL lam3 k (last (x::xs) 0)=
 muL lam3^Z.of_nat m * vL lam3 k (shift3 ka n r).
Proof.
 intros k m (((_ & _ & G & _) & _) & _ & _ & H).
 change (GeoL lam3 k (x::xs)) in G.
 change (shift3 ka (S m+n) r=lam3*x+k) in H.
 apply (proj1 (vL_aff lam3 lam3_ge _ _ _) ) in H.
 unfold k in H. rewrite shift_add,Nat2Z.inj_succ,Z.pow_succ_r in H by lia.
 fold k in H.
 rewrite <-Z.mul_assoc in H.
 apply Z.mul_reg_l in H;[|pose proof lam3_ge;lia].
 rewrite (Z.mul_comm _ (vL lam3 k _)).
 apply (Z.mul_reg_l _ _ (lam3^Z.of_nat m) ltac:(apply Z.pow_nonzero;pose proof lam3_ge;lia)).
 pose proof (geo_last _ _ _ _ G) as J. fold m in J. rewrite J. rewrite Z.mul_assoc,H,Z.mul_comm. reflexivity.
Qed.
Lemma fourth_digit ka r n x xs y j :
 let m:=length xs in
 aligned3 ka (shift3 ka (S m+n) r) (freshL (x::xs) y) ->
 2*Z.of_nat j+2<=32*Z.of_nat n ->
 (mZ j | vL lam3 (kap3K ka) (last (x::xs) 0)).
Proof.
 intros m A H. rewrite (last4_eq _ _ _ _ _ _ A).
 apply Z.divide_mul_r.
 replace n with (n+0)%nat at 1 by lia. rewrite shift_add.
 apply Z.divide_mul_l. rewrite mZ_2.
 eapply Z.divide_trans with (2^(32*Z.of_nat n)).
 - exists (2^(32*Z.of_nat n-(2*Z.of_nat j+2))). rewrite <-Z.pow_add_r by lia. f_equal;lia.
 - rewrite Z.pow_mul_r by lia.
   assert (E:lam3=81149487351855282289549413598155481*2^32) by (rewrite lam3_num;reflexivity).
   rewrite E,Z.pow_mul_l by lia. apply Z.divide_mul_r. reflexivity.
Qed.

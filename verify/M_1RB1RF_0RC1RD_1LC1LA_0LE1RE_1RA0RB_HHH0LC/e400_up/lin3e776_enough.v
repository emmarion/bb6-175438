From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e9_inv lin3e27_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e774_residue lin3e38_lvk lin3e271_full lin3e230_tight lin3e35_kap lin3e35_hcr lin3e38_sz lin3e227_upper.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Definition enoughSlot P g :=
 256*scale P*scale P+18*Z.of_nat P+40+4100<=Z.of_N g.
Local Opaque OGc LpN.
Lemma enough_math X n l u b c :
 976<=n -> n<=l -> 4*X=3*l+1 ->
 4096*(X*X)-5000*X<=15*u -> 0<=b -> 0<=c ->
 256*X*X+18*n+40+4100<=Z.of_N (Z.to_N
   (Z.of_N (Z.to_N ((128*X+1)*b+u))-4+4*c-(24*l-9*n-4)-(6*l-6+(2*l-3*n+2)))).
Proof.
 intros. pose proof (no_loss ((128*X+1)*b+u)).
 match goal with |- _<=Z.of_N (Z.to_N ?A) => pose proof (no_loss A) end.
 assert (G:0<=(128*X+1)*b) by (apply Z.mul_nonneg_nonneg;lia).
 assert (J:700*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 replace (256*X*X) with (256*(X*X)) by ring. lia.
Qed.
Lemma fee_enough P b c : RegSz P -> 0<=b -> 0<=c ->
 enoughSlot P (train_cost P b c).
Proof.
 intros R B C. pose proof (OG_R P R) as F. fold (scale P) in F.
 pose proof (pow4_L P) as E. fold (scale (S P)) in E. rewrite scaleS in E.
 pose proof (LpN_lin P). pose proof (proj1 R).
 unfold enoughSlot,train_cost,gz,tollL. cbv zeta.
 rewrite (KR_R P R),(UoN_R P R),(KdC_R P R).
 fold (scale P).
 pose proof (enough_math (scale P) (Z.of_nat P) (Z.of_N (LpN P)) (OGc (S P) (KR P) true) b c ltac:(lia) ltac:(lia) E F B C) as Z. rewrite (KR_R P R) in Z. exact Z.
Qed.

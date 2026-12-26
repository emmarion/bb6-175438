From L3 Require lin3e17_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e27_merge.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvk lin3e38_sz lin3e39_sz.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma charge_limits n : RegSz n ->
 let a:=4^Z.of_nat n in
 200*(a*a)<=PEc (S n) (KR n) true<=1024*(a*a).
Proof.
 intros R a. pose proof (proj1 R) as N0.
 pose proof (A_big _ R) as A. pose proof (L_A _ R) as L.
 pose proof (lin3e38_lvk.p4_lin n ltac:(lia)) as B.
 pose proof (lin3e17_law.cK_closed n) as C.
 assert (D:4*4^Z.of_nat (2*S n-3)=a*a).
 { unfold a. change 4 with (4^1) at 1. rewrite <- !Z.pow_add_r by lia. f_equal. lia. }
 assert (E:16^Z.of_nat (S n)=16*(a*a)).
 { unfold a. change 16 with (4*4) at 1. rewrite Z.pow_mul_l,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. }
 rewrite E,Nat2Z.inj_succ,Z.pow_succ_r in C by lia.
 split.
 - pose proof (OG_R _ R) as O. pose proof (OGPE_R _ R). fold a in A,L,B,O.
   assert (J:1000000*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
 - unfold PEc. replace (S n-1)%nat with n by lia. rewrite (KR_R _ R),(Cw_R _ R).
 change (Z.of_nat (hdd true)) with 0. fold a in A,L,B,C |- *.
 assert (M:0<=a*(24*Z.of_N (LpN n)-9*Z.of_nat n-4+(-12*Z.of_N (LpN n)-3*Z.of_nat n-16)))
   by (apply Z.mul_nonneg_nonneg;lia).
 assert (J:1000000*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 lia.
Qed.

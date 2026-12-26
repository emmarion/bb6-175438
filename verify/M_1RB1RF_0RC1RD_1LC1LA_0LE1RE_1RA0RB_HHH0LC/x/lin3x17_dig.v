From L3 Require lin3e223_place lin3e27_geo lin3e302_pure lin3e39_inst lin3e514_deficit lin3e9_inv lin3h22_values lin3h30_ladder lin3h32_line lin3h32_rows lin3h36_four lin3h41_class lin3h41_four lin3i31_base lin3x15_dig lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e39_inst lin3e9_inv lin3e514_deficit lin3e223_place lin3e27_geo lin3h22_values lin3e302_pure lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h41_class lin3h32_rows lin3h36_four lin3h41_four lin3e39_inst lin3e9_inv.
Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
From L3 Require Import lin3e27_geo lin3e39_inst lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h41_four.
Local Open Scope Z_scope.
Lemma unit_long ka F h : (6<=ka)%nat -> (S h<=183)%nat ->
 (lin3e9_inv.mZ h | 15*(F*(cfL (lamT 2) 4 1*lin3h36_four.W4 ka (coefAt 4 1)))).
Proof.
 intros K H. unfold lin3h36_four.W4. rewrite (alg5 F _ _ _ _ _).
 apply (lin3h41_class.seed_aligned ka h 160 _ K ltac:(lia)).
 assert (A:(4^96 | cfL (lamT 2) 4 1)).
 { destruct lin3i31_base.lam4_div as [t E]. unfold cfL. change (4-1)%nat with 3%nat. change (Z.of_nat 3) with 3. generalize (muL (lamT 2)^Z.of_nat 1). intro m.
   rewrite E. exists (m*t^3). clear E. change 96 with (32*3). rewrite Z.pow_mul_r by lia. generalize (4^32). clear. intros. ring. }
 pose proof (Z.divide_trans _ _ _ lin3x15_dig.lam2_deep (lin3x15_dig.coef_deep 4 1 ltac:(lia))) as B.
 destruct A as [a A], B as [b B]. rewrite A,B. change (4^Z.of_nat 160) with (4^(96+64)). rewrite Z.pow_add_r by lia.
 generalize (4^96),(4^64),(factor (upstairs ka) lam3),(factor (upperP ka) lam2). clear. intros p q f1 f2. exists (F*a*f1*f2*b). ring.
Qed.
Lemma occurs_form u k : (3*k<=2*u+2)%nat -> lin3x17_row.occurs (cfL lam3 u k*(muL lam2*lam2^2)).
Proof.
 intro H. exists u,k. split;[exact H|]. rewrite (lin3h32_rows.cf_coef u k ltac:(lia)). unfold wt.
 change (Z.of_nat (2*0+1)) with 1. change (Z.of_nat (2*0+2)) with 2. rewrite Z.pow_1_r. reflexivity.
Qed.

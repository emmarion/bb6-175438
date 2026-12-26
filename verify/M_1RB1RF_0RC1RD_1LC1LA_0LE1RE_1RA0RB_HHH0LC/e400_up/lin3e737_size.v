From L3 Require lin3e227_upper lin3e271_full lin3e38_sz lin3e42_fast lin3e722_cap lin3e722_gap lin3e722_price lin3e93_sweep lin3e9_inv.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e38_sz lin3e42_fast lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e131_foldw.vfrzW lin3e131_foldw.frz1F.
From L3 Require Import lin3e38_sz lin3e722_cap lin3e722_gap lin3e722_price lin3e9_inv lin3e227_upper lin3e271_full lin3e93_sweep.
Local Open Scope Z_scope.
Lemma half_cap P :
 2048*(4^Z.of_nat P*4^Z.of_nat P)<=p4 (2*P+6).
Proof.
 rewrite p4_eq. replace (Z.of_nat (2*P+6)) with (6+(Z.of_nat P+Z.of_nat P)) by lia.
 rewrite !Z.pow_add_r by lia. change (4^6) with 4096.
 pose proof (Z.square_nonneg (4^Z.of_nat P)). unfold Z.square in *. lia.
Qed.
Lemma small_charge P b c :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c ->
 Z.of_N (train_cost P b c)<=p4 (2*P+6).
Proof.
 intros R D (B & U & Digit) (C & V & _).
 pose proof (proj1 R) as L.
 destruct (paid_band _ _ _ _ b c (A_big P L) (L_A _ L) (Nat2Z.is_nonneg P)
   (n_A _ L) (og_full P R) B U C V) as [J H].
 pose proof (half_cap P). pose proof (A_big P L).
 unfold train_cost,gz,tollL. rewrite (Z2N.id _ J).
 rewrite (KR_R _ L) in H|-*. rewrite (UK_R _ L). rewrite Z2N.id by lia. lia.
Qed.

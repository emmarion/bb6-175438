From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xd8_reg lin3xm8_reg lin3xo1_reg lin3xp0_reg lin3xp1_reg lin3xp7_reg lin3xq3_reg lin3xq9_reg lin3xr3_reg.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_level lin3xh0_reg.
Local Open Scope nat_scope.
(* lin3xs3_reg: FIFTH MERGE, regular and child: allR9 = lin3xq3_reg.kidZ (276: child, row two unpaid at a date 0 mod 4, stop Wide)
   over lin3xq9_reg.foldWideR (fold CrossThree with a lean head, 15/4 < R <= 5) over lin3xr3_reg.allR7 (274, 286, 278 over lin3xo1_reg.allR5).
   The two new branches look at the level mod 4 first (0 and 3), so at most one of them runs on any table.
   n0 = level - 5, z = level - 7; table type lin3xh0_reg.anyLevel, unchanged.  Only a case split into the branches' own theorems; no new mathematics, no cap of its own.
   NAMES: allR8 is lin3exr_cond's (= zeroOver lin3xr3_reg.allR7, contained here: keep_allR8); lin3xq3_reg.allR7 is not lin3xr3_reg.allR7.  Always write the module name. *)
Definition allR9 : nat->nat->anyLevel->bool := lin3xq3_reg.zeroOver (lin3xq9_reg.foldOver lin3xr3_reg.allR7).
Theorem all_levelR9 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> allR9 n0 z t=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof. exact (lin3xq3_reg.zero_over_level _ (lin3xq9_reg.fold_over_level _ lin3xr3_reg.all_levelR7) n0 z t src). Qed.
Theorem all_lineR9 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> allR9 n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof. exact (lin3xq3_reg.zero_over_line _ (lin3xq9_reg.fold_over_line _ lin3xr3_reg.all_lineR7) n0 z t src). Qed.
(* KEEP: whatever an absorbed checker accepted is accepted, no side condition *)
Theorem keep_allR7 n0 z t : lin3xr3_reg.allR7 n0 z t=true -> allR9 n0 z t=true.
Proof. intro H. exact (lin3xq3_reg.zero_over_keep _ n0 z t (lin3xq9_reg.fold_over_keep _ n0 z t H)). Qed.
Theorem keep_kidZ n0 z r : lin3xq3_reg.kidZ n0 z r=true -> allR9 n0 z (Reg r)=true.
Proof. exact (lin3xq3_reg.zero_over_new _ n0 z r). Qed.
Theorem keep_foldWideR n0 z r : lin3xq9_reg.foldWideR n0 z r=true -> allR9 n0 z (Reg r)=true.
Proof. intro H. exact (lin3xq3_reg.zero_over_keep _ n0 z _ (lin3xq9_reg.fold_over_new _ n0 z r H)). Qed.
Lemma keep_zeroOver old : (forall n0 z t,old n0 z t=true -> allR9 n0 z t=true) -> forall n0 z t,lin3xq3_reg.zeroOver old n0 z t=true -> allR9 n0 z t=true.
Proof.
 intros Old n0 z t H. unfold lin3xq3_reg.zeroOver in H. destruct t as [r|r|r];try exact (Old _ _ _ H).
 destruct (lin3xq3_reg.kidZ n0 z r) eqn:E;[exact (keep_kidZ n0 z r E)|exact (Old _ _ _ H)].
Qed.
(* the left side is lin3exr_cond.allR8, written out so that this file does not import that stage *)
Theorem keep_allR8 n0 z t : lin3xq3_reg.zeroOver lin3xr3_reg.allR7 n0 z t=true -> allR9 n0 z t=true.
Proof. exact (keep_zeroOver _ keep_allR7 n0 z t). Qed.
Theorem keep_allR6 n0 z t : lin3xp0_reg.allR6 n0 z t=true -> allR9 n0 z t=true.
Proof. intro H. exact (keep_allR7 _ _ _ (lin3xr3_reg.keep_allR6_278 n0 z t H)). Qed.
Theorem keep_allR7_276 n0 z t : lin3xq3_reg.allR7 n0 z t=true -> allR9 n0 z t=true.
Proof. exact (keep_zeroOver _ keep_allR6 n0 z t). Qed.
Theorem keep_allRF n0 z t : lin3xq9_reg.allRF n0 z t=true -> allR9 n0 z t=true.
Proof.
 intro H. unfold lin3xq9_reg.allRF,lin3xq9_reg.foldOver in H. destruct t as [r|r|r];try exact (keep_allR6 _ _ _ H).
 destruct (lin3xq9_reg.foldWideR n0 z r) eqn:E;[exact (keep_foldWideR n0 z r E)|exact (keep_allR6 _ _ _ H)].
Qed.
Theorem keep_allR5 n0 z t : lin3xo1_reg.allR5 n0 z t=true -> allR9 n0 z t=true.
Proof. intro H. exact (keep_allR7 _ _ _ (lin3xr3_reg.keep_allR5 n0 z t H)). Qed.
Theorem keep_allR n0 z r : lin3xd8_reg.allR n0 z r=true -> allR9 n0 z (Reg r)=true.
Proof. intro H. exact (keep_allR5 _ _ _ (lin3xo1_reg.keep_allR2 _ _ _ (lin3xh0_reg.keep_allR n0 z r H))). Qed.

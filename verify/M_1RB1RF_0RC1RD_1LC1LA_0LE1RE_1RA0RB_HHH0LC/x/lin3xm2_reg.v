From BusyCoq Require BB62 TM.
From L3 Require lin3xd8_reg lin3xg0_reg lin3xi9_reg lin3xi2_reg lin3xi2_pass lin3xh0_reg lin3xh1_reg lin3xj5_kid lin3xk0_kid lin3y04_level lin3xe2_reg lin3i22_rear lin3v05_end lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3w48_fast lin3y03_num lin3y03_level.
From L3 Require Import lin3xh0_reg.
Local Open Scope nat_scope.
(* lin3xm2_reg: ONE checker for every regular and child level, second merge.  n0 = level - 5, z = level - 7; the table type is lin3xh0_reg.anyLevel (Reg / Old / Uni), unchanged.
   Pinch and fold: lin3xi2_reg.zeroLevelT (226: row two unpaid at 0 mod 4), then allC, which is lin3xh0_reg.allR2 there.
   Child: lin3xk0_kid.allC = kidL (220) / lin3xj5_kid.kidH (216) / allR2.
   Only a case split into the branches' own theorems; no new mathematics, no cap of its own. *)
Definition allR3 (n0 z:nat) (t:anyLevel) : bool :=
 if Nat.eqb (level (S n0) mod 4) 0 then lin3xk0_kid.allC n0 z t
 else match t with Reg r => if lin3xi2_reg.zeroLevelT n0 z r then true else lin3xk0_kid.allC n0 z t | _ => lin3xk0_kid.allC n0 z t end.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
Theorem all_levelR3 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> allR3 n0 z t=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H M. unfold allR3 in H. rewrite (proj2 (Nat.eqb_neq _ _) M) in H. destruct t as [r|r|r];try exact (lin3xk0_kid.allC_level n0 z _ src Start Nx H M).
 destruct (lin3xi2_reg.zeroLevelT n0 z r) eqn:E;[exact (lin3xi2_reg.zero_level n0 z r src Start Nx E)|exact (lin3xk0_kid.allC_level n0 z _ src Start Nx H M)].
Qed.
Theorem all_lineR3 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> allR3 n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof. intros Start Nx H M. unfold allR3 in H. rewrite (proj2 (Nat.eqb_eq _ _) M) in H. exact (lin3xk0_kid.allC_line n0 z t src Start Nx H M). Qed.
(* KEEP: whatever an absorbed checker accepted is accepted *)
Theorem keep_allC n0 z t : lin3xk0_kid.allC n0 z t=true -> allR3 n0 z t=true.
Proof. intro H. unfold allR3. rewrite H. destruct (Nat.eqb (level (S n0) mod 4) 0);[reflexivity|]. destruct t as [r|r|r];try reflexivity. destruct (lin3xi2_reg.zeroLevelT n0 z r);reflexivity. Qed.
Theorem keep_allR2 n0 z t : allR2 n0 z t=true -> allR3 n0 z t=true.
Proof. intro H. exact (keep_allC n0 z t (lin3xk0_kid.allC_keep n0 z t H)). Qed.
Lemma zero_route n0 z r : lin3xi2_reg.zeroLevelT n0 z r=true -> Nat.eqb (level (S n0) mod 4) 0=false.
Proof.
 intro H. unfold lin3xi2_reg.zeroLevelT in H. cbv zeta in H. do 2 (apply both in H;destruct H as (H & _)). apply both in H. destruct H as (_ & H).
 unfold lin3xi2_reg.stopZ in H. cbv zeta in H. destruct (Nat.eqb (level (S n0) mod 4) 0) eqn:E;[exfalso|reflexivity]. apply Nat.eqb_eq in E.
 destruct (modT (level (S n0)) 2 &&& lin3xg0_reg.gapT4 (level (S n0)) (gQ r) &&& lin3y04_switch.leftT (S (S n0)) (gQ r)) eqn:G.
 - apply both in G. destruct G as (G & _). apply both in G. destruct G as (G & _). unfold modT in G. rewrite E in G. discriminate G.
 - apply both in H. destruct H as (H & _). unfold lin3xi2_pass.stopRB in H. rewrite E in H. discriminate H.
Qed.
Theorem keep_zeroLevel n0 z r : lin3xi2_reg.zeroLevelT n0 z r=true -> allR3 n0 z (Reg r)=true.
Proof. intro H. unfold allR3. rewrite (zero_route n0 z r H),H. reflexivity. Qed.
Theorem keep_regZ n0 z r : lin3xi2_reg.regZ n0 z r=true -> allR3 n0 z (Reg r)=true.
Proof. unfold lin3xi2_reg.regZ. destruct (lin3xi2_reg.zeroLevelT n0 z r) eqn:E;[intros _;exact (keep_zeroLevel n0 z r E)|intro H;exact (keep_allR2 n0 z _ (keep_regSw n0 z r H))]. Qed.
Theorem keep_allS3 n0 z r : lin3xi9_reg.allS n0 z r=true -> allR3 n0 z (Reg r)=true.
Proof. intro H. exact (keep_allR2 n0 z _ (keep_allS n0 z r H)). Qed.
Theorem keep_allK n0 z r : lin3xj5_kid.allK n0 z r=true -> allR3 n0 z (Reg r)=true.
Proof. intro H. exact (keep_allC n0 z _ (lin3xk0_kid.allC_keepK n0 z r H)). Qed.
Lemma kidH_route n0 z r : lin3xj5_kid.kidH n0 z r=true -> Nat.eqb (level (S n0) mod 4) 0=true.
Proof. intro H. unfold lin3xj5_kid.kidH in H. cbv zeta in H. do 6 (apply both in H;destruct H as (H & _)). apply both in H. exact (proj2 H). Qed.
Theorem keep_kidH n0 z r : lin3xj5_kid.kidH n0 z r=true -> allR3 n0 z (Reg r)=true.
Proof. intro H. apply keep_allK. unfold lin3xj5_kid.allK. rewrite (kidH_route n0 z r H),H. reflexivity. Qed.
Lemma kidL_route n0 z r : lin3xk0_kid.kidL n0 z r=true -> Nat.eqb (level (S n0) mod 4) 0=true.
Proof.
 intro H. unfold lin3xk0_kid.kidL in H. destruct (lin3xk0_kid.isLean (gS r));[|discriminate H].
 destruct (lin3xk0_kid.kidXL n0 z r) eqn:E1;[|destruct (lin3xk0_kid.kidYL n0 z r) eqn:E2;[|destruct (lin3xk0_kid.kidOL n0 z r) eqn:E3]].
 - clear H. unfold lin3xk0_kid.kidXL in E1. cbv zeta in E1. do 6 (apply both in E1;destruct E1 as (E1 & _)). apply both in E1. exact (proj2 E1).
 - clear H. unfold lin3xk0_kid.kidYL in E2. cbv zeta in E2. do 4 (apply both in E2;destruct E2 as (E2 & _)). apply both in E2. exact (proj2 E2).
 - clear H. unfold lin3xk0_kid.kidOL in E3. cbv zeta in E3. do 6 (apply both in E3;destruct E3 as (E3 & _)). apply both in E3. exact (proj2 E3).
 - unfold lin3xk0_kid.kidHL in H. cbv zeta in H. do 6 (apply both in H;destruct H as (H & _)). apply both in H. exact (proj2 H).
Qed.
Theorem keep_kidL n0 z r : lin3xk0_kid.kidL n0 z r=true -> allR3 n0 z (Reg r)=true.
Proof. intro H. apply keep_allC. apply lin3xk0_kid.allC_lean;[exact (proj1 (Nat.eqb_eq _ _) (kidL_route n0 z r H))|exact H]. Qed.

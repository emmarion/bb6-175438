From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xm2_reg lin3xm8_reg lin3xn0_reg lin3xo1_reg lin3xp0_reg lin3xp1_reg lin3xp7_reg.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_level lin3xh0_reg.
Local Open Scope nat_scope.
(* lin3xr3_reg: FOURTH MERGE, regular and child: allR7 = lin3xp7_reg.highGoneT (274: High root at a date 3 mod 4, row two gone at its extra visit)
   over lin3xp1_reg.oneAnyR (286: pinch CrossOne to R <= 5, any head, levels 6 mod 8) over lin3xp0_reg.threeWideR (278: pinch CrossThree lean to R <= 5) over lin3xo1_reg.allR5.
   Order: cheapest first test first (highGoneT reads the table's labels, oneAnyR the level mod 8, threeWideR the level mod 4).
   n0 = level - 5, z = level - 7; table type lin3xh0_reg.anyLevel, unchanged.  Only a case split into the branches' own theorems; no new mathematics, no cap of its own.
   NAMES: lin3xp0_reg.allR6 and lin3xp7_reg.allR6 are two different checkers; lin3xq3_reg.allR7 (level 276's stage) is not this allR7.  Always write the module name. *)
Definition allR7 : nat->nat->anyLevel->bool := lin3xp7_reg.goneOver (lin3xp1_reg.oneAnyOver (lin3xp0_reg.threeOver lin3xo1_reg.allR5)).
Theorem all_levelR7 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> allR7 n0 z t=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof. exact (lin3xp7_reg.gone_over_level _ (lin3xp1_reg.one_over_level _ (lin3xp0_reg.three_over_level _ lin3xo1_reg.all_levelR5)) n0 z t src). Qed.
Theorem all_lineR7 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> allR7 n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof. exact (lin3xp7_reg.gone_over_line _ (lin3xp1_reg.one_over_line _ (lin3xp0_reg.three_over_line _ lin3xo1_reg.all_lineR5)) n0 z t src). Qed.
(* KEEP: whatever an absorbed checker accepted is accepted, no side condition *)
Theorem keep_allR6_278 n0 z t : lin3xp0_reg.allR6 n0 z t=true -> allR7 n0 z t=true.
Proof. intro H. exact (lin3xp7_reg.gone_over_keep _ n0 z t (lin3xp1_reg.one_over_keep _ n0 z t H)). Qed.
Theorem keep_allR5 n0 z t : lin3xo1_reg.allR5 n0 z t=true -> allR7 n0 z t=true.
Proof. intro H. exact (keep_allR6_278 _ _ _ (lin3xp0_reg.keep_allR5 n0 z t H)). Qed.
Theorem keep_threeWideR n0 z r : lin3xp0_reg.threeWideR n0 z r=true -> allR7 n0 z (Reg r)=true.
Proof. intro H. exact (keep_allR6_278 _ _ _ (lin3xp0_reg.keep_threeWideR n0 z r H)). Qed.
Theorem keep_oneAnyR n0 z r : lin3xp1_reg.oneAnyR n0 z r=true -> allR7 n0 z (Reg r)=true.
Proof. intro H. exact (lin3xp7_reg.gone_over_keep _ n0 z _ (lin3xp1_reg.one_over_new _ n0 z r H)). Qed.
Theorem keep_highGoneT n0 z r : lin3xp7_reg.highGoneT n0 z r=true -> allR7 n0 z (Reg r)=true.
Proof. intro H. unfold allR7,lin3xp7_reg.goneOver. rewrite H. reflexivity. Qed.
Theorem keep_allO1_286 n0 z t : lin3xp1_reg.allO1 n0 z t=true -> allR7 n0 z t=true.
Proof.
 intro H. unfold lin3xp1_reg.allO1,lin3xp1_reg.oneAnyOver in H. destruct t as [r|r|r];try exact (keep_allR5 _ _ _ H).
 destruct (lin3xp1_reg.oneAnyR n0 z r) eqn:E;[exact (keep_oneAnyR n0 z r E)|exact (keep_allR5 _ _ _ H)].
Qed.
Theorem keep_allR6_274 n0 z t : lin3xp7_reg.allR6 n0 z t=true -> allR7 n0 z t=true.
Proof.
 intro H. unfold lin3xp7_reg.allR6,lin3xp7_reg.goneOver in H. destruct t as [r|r|r];try exact (keep_allR5 _ _ _ H).
 destruct (lin3xp7_reg.highGoneT n0 z r) eqn:E;[exact (keep_highGoneT n0 z r E)|exact (keep_allR5 _ _ _ H)].
Qed.
Theorem keep_allR4 n0 z t : lin3xn0_reg.allR4 n0 z t=true -> allR7 n0 z t=true.
Proof. intro H. exact (keep_allR5 _ _ _ (lin3xo1_reg.keep_allR4 n0 z t H)). Qed.
Theorem keep_allR3 n0 z t : lin3xm2_reg.allR3 n0 z t=true -> allR7 n0 z t=true.
Proof. intro H. exact (keep_allR5 _ _ _ (lin3xo1_reg.keep_allR3 n0 z t H)). Qed.

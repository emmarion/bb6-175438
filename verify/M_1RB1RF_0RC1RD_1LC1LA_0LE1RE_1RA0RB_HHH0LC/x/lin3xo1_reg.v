From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xk0_kid lin3xm2_reg lin3xn0_reg lin3xm8_reg.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3xh0_reg.
Local Open Scope nat_scope.
(* lin3xo1_reg: THIRD MERGE, regular and child: allR5 = the pinch's CrossTwo with a lean head (lin3xm8_reg.twoLeanR, 242) over lin3xn0_reg.allR4
   (= the fold's CrossThree with a lean head, 247, over lin3xm2_reg.allR3).  n0 = level - 5, z = level - 7; table type lin3xh0_reg.anyLevel, unchanged.
   Only a case split into the branches' own theorems; no new mathematics, no cap of its own. *)
Definition allR5 : nat->nat->anyLevel->bool := lin3xm8_reg.twoLeanOver lin3xn0_reg.allR4.
Theorem all_levelR5 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> allR5 n0 z t=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof. exact (lin3xm8_reg.two_over_level _ lin3xn0_reg.all_levelR4 n0 z t src). Qed.
Theorem all_lineR5 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> allR5 n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof. exact (lin3xm8_reg.two_over_line _ lin3xn0_reg.all_lineR4 n0 z t src). Qed.
(* KEEP: whatever an absorbed checker accepted is accepted, no side condition *)
Theorem keep_allR4 n0 z t : lin3xn0_reg.allR4 n0 z t=true -> allR5 n0 z t=true.
Proof. exact (lin3xm8_reg.two_over_keep _ n0 z t). Qed.
Theorem keep_twoLeanR n0 z r : lin3xm8_reg.twoLeanR n0 z r=true -> allR5 n0 z (Reg r)=true.
Proof. exact (lin3xm8_reg.two_over_new _ n0 z r). Qed.
Theorem keep_leanF n0 z r : lin3xn0_reg.leanF n0 z r=true -> allR5 n0 z (Reg r)=true.
Proof. intro H. exact (keep_allR4 _ _ _ (lin3xn0_reg.keep_leanF n0 z r H)). Qed.
Theorem keep_allR3 n0 z t : lin3xm2_reg.allR3 n0 z t=true -> allR5 n0 z t=true.
Proof. intro H. exact (keep_allR4 _ _ _ (lin3xn0_reg.keep_allR3 n0 z t H)). Qed.
Theorem keep_allTL n0 z t : lin3xm8_reg.allTL n0 z t=true -> allR5 n0 z t=true.
Proof.
 intro H. unfold lin3xm8_reg.allTL,lin3xm8_reg.twoLeanOver in H. destruct t as [r|r|r];try exact (keep_allR3 _ _ _ H).
 destruct (lin3xm8_reg.twoLeanR n0 z r) eqn:E;[exact (keep_twoLeanR n0 z r E)|exact (keep_allR3 _ _ _ H)].
Qed.
Theorem keep_allR2 n0 z t : allR2 n0 z t=true -> allR5 n0 z t=true.
Proof. intro H. exact (keep_allR3 _ _ _ (lin3xm2_reg.keep_allR2 n0 z t H)). Qed.

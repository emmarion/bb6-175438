From BusyCoq Require BB62 TM.
From L3 Require lin3ex4_wide lin3x92_level lin3xd7_reg lin3i22_rear lin3v05_end lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
(* lin3xd8_reg: ONE checker for every regular and child level with a proved branch.  Index n0 = level - 5, z = level - 7 (the premise is nextAt n0 z).
   Branches: lin3ex4_wide.allW (prodT, regT, regT1, regT3, kidX, kidY, kidO, kidW, kidT, switchT), lin3xd7_reg.lowLevelT (row two unpaid, over3E in place of overE),
   lin3x92_level.regT5 (fold, lift band with the root row's marker 0 gone, toll paid).  Only a case split into those theorems. *)
Definition allR (n0 z:nat) (r:RegLevel) : bool :=
 if Nat.eqb (level (S n0) mod 4) 0 then lin3ex4_wide.allW n0 z r
 else if lin3xd7_reg.lowLevelT n0 z r then true
 else if lin3x92_level.regT5 n0 z r then true
 else lin3ex4_wide.allW n0 z r.
Theorem all_levelR n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> allR n0 z r=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H M. unfold allR in H. rewrite (proj2 (Nat.eqb_neq _ _) M) in H.
 destruct (lin3xd7_reg.lowLevelT n0 z r) eqn:E1;[exact (lin3xd7_reg.low_level n0 z r src Start Nx E1)|].
 destruct (lin3x92_level.regT5 n0 z r) eqn:E2;[exact (lin3x92_level.fold_lift_level n0 z r src Start Nx E2)|].
 exact (lin3ex4_wide.all_levelW n0 z r src Start Nx H M).
Qed.
Theorem all_lineR n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> allR n0 z r=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof.
 intros Start Nx H M. unfold allR in H. rewrite (proj2 (Nat.eqb_eq _ _) M) in H. exact (lin3ex4_wide.all_lineW n0 z r src Start Nx H M).
Qed.
(* whatever the closer accepted is accepted *)
Theorem all_keepR n0 z r : lin3ex4_wide.allW n0 z r=true -> allR n0 z r=true.
Proof. intro H. unfold allR. destruct (Nat.eqb (level (S n0) mod 4) 0),(lin3xd7_reg.lowLevelT n0 z r),(lin3x92_level.regT5 n0 z r);auto. Qed.

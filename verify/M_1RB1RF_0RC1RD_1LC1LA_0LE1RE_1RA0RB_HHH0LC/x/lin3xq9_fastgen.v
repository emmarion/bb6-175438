(* lin3xq9_fastgen (written by work/lin3xg8/genfast.py): fast copies of the checkers lin3xq9_reg.foldWideR.
   q_MODULE_NAME = the definition of lin3MODULE.NAME with the products, squares and powers of lin3xg8_pow; q_.._ok: it is EQUAL to the old one for all arguments.  2 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3w48_fast.
From L3 Require lin3xg0_reg.
From L3 Require lin3xp0_reg.
From L3 Require lin3xq9_reg.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_level.
From L3 Require lin3y03_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_more.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Definition q_xp0_reg_threeWideT := ltac:(let b:=eval cbv delta [lin3xp0_reg.threeWideT] in lin3xp0_reg.threeWideT in let b:=eval pattern lin3y03_num.ltT,lin3y03_num.geT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_ltT q_y03_num_geT) in exact r end).
Lemma q_xp0_reg_threeWideT_ok (k : nat) (Q : BinNums.Z) : q_xp0_reg_threeWideT k Q=lin3xp0_reg.threeWideT k Q.
Proof. unfold q_xp0_reg_threeWideT,lin3xp0_reg.threeWideT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_ltT_ok,?q_y03_num_geT_ok). Qed.
Definition q_xq9_reg_foldWideR := ltac:(let b:=eval cbv delta [lin3xq9_reg.foldWideR] in lin3xq9_reg.foldWideR in let b:=eval pattern lin3xp0_reg.threeWideT,lin3y03_num.rootT,lin3xg0_reg.rowR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xp0_reg_threeWideT q_y03_num_rootT q_xg0_reg_rowR) in exact r end).
Lemma q_xq9_reg_foldWideR_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xq9_reg_foldWideR n0 z r=lin3xq9_reg.foldWideR n0 z r.
Proof. unfold q_xq9_reg_foldWideR,lin3xq9_reg.foldWideR. cbv zeta. eqs ltac:(rewrite ?q_xp0_reg_threeWideT_ok,?q_y03_num_rootT_ok,?q_xg0_reg_rowR_ok). Qed.

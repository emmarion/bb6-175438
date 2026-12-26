(* lin3xn0_fast (written by work/lin3xg8/genfast.py): fast copies of the checkers lin3xn0_reg.leanF.
   q_MODULE_NAME = the definition of lin3MODULE.NAME with the products, squares and powers of lin3xg8_pow; q_.._ok: it is EQUAL to the old one for all arguments.  2 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3w48_fast.
From L3 Require lin3xg0_reg.
From L3 Require lin3xn0_reg.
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
Definition q_xn0_reg_stopF := ltac:(let b:=eval cbv delta [lin3xn0_reg.stopF] in lin3xn0_reg.stopF in let b:=eval pattern lin3y03_num.stopT in b in match b with ?G _ => let r:=eval cbv beta in (G q_y03_num_stopT) in exact r end).
Lemma q_xn0_reg_stopF_ok (k : nat) (Q : BinNums.Z) : q_xn0_reg_stopF k Q=lin3xn0_reg.stopF k Q.
Proof. unfold q_xn0_reg_stopF,lin3xn0_reg.stopF. cbv zeta. eqs ltac:(rewrite ?q_y03_num_stopT_ok). Qed.
Definition q_xn0_reg_leanF := ltac:(let b:=eval cbv delta [lin3xn0_reg.leanF] in lin3xn0_reg.leanF in let b:=eval pattern lin3xn0_reg.stopF,lin3y03_num.rootT,lin3xg0_reg.rowR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xn0_reg_stopF q_y03_num_rootT q_xg0_reg_rowR) in exact r end).
Lemma q_xn0_reg_leanF_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xn0_reg_leanF n0 z r=lin3xn0_reg.leanF n0 z r.
Proof. unfold q_xn0_reg_leanF,lin3xn0_reg.leanF. cbv zeta. eqs ltac:(rewrite ?q_xn0_reg_stopF_ok,?q_y03_num_rootT_ok,?q_xg0_reg_rowR_ok). Qed.

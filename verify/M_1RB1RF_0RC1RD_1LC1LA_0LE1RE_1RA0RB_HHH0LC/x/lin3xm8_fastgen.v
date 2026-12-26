(* lin3xm8_fastgen (written by work/lin3xg8/genfast.py): fast copies of the checkers lin3xm8_reg.twoLeanR.
   q_MODULE_NAME = the definition of lin3MODULE.NAME with the products, squares and powers of lin3xg8_pow; q_.._ok: it is EQUAL to the old one for all arguments.  2 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3w48_fast.
From L3 Require lin3xg0_reg.
From L3 Require lin3xm8_reg.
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
Definition q_xm8_reg_twoLeanT := ltac:(let b:=eval cbv delta [lin3xm8_reg.twoLeanT] in lin3xm8_reg.twoLeanT in let b:=eval pattern lin3y03_num.ltT,lin3y03_num.geT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_ltT q_y03_num_geT) in exact r end).
Lemma q_xm8_reg_twoLeanT_ok (k : nat) (Q : BinNums.Z) : q_xm8_reg_twoLeanT k Q=lin3xm8_reg.twoLeanT k Q.
Proof. unfold q_xm8_reg_twoLeanT,lin3xm8_reg.twoLeanT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_ltT_ok,?q_y03_num_geT_ok). Qed.
Definition q_xm8_reg_twoLeanR := ltac:(let b:=eval cbv delta [lin3xm8_reg.twoLeanR] in lin3xm8_reg.twoLeanR in let b:=eval pattern lin3xm8_reg.twoLeanT,lin3y03_num.rootT,lin3xg0_reg.rowR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xm8_reg_twoLeanT q_y03_num_rootT q_xg0_reg_rowR) in exact r end).
Lemma q_xm8_reg_twoLeanR_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xm8_reg_twoLeanR n0 z r=lin3xm8_reg.twoLeanR n0 z r.
Proof. unfold q_xm8_reg_twoLeanR,lin3xm8_reg.twoLeanR. cbv zeta. eqs ltac:(rewrite ?q_xm8_reg_twoLeanT_ok,?q_y03_num_rootT_ok,?q_xg0_reg_rowR_ok). Qed.

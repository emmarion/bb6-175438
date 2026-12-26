(* lin3xi9_fast (written by work/lin3xg8/genfast.py): fast copies of the checkers lin3xi9_reg.shT.
   q_MODULE_NAME = the definition of lin3MODULE.NAME with the products, squares and powers of lin3xg8_pow; q_.._ok: it is EQUAL to the old one for all arguments.  2 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3w48_fast.
From L3 Require lin3xg0_reg.
From L3 Require lin3xi9_reg.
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
Definition q_xi9_reg_shortS := ltac:(let b:=eval cbv delta [lin3xi9_reg.shortS] in lin3xi9_reg.shortS in let b:=eval pattern lin3y03_num.leT,lin3y03_num.gtT,lin3y03_num.stopT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_leT q_y03_num_gtT q_y03_num_stopT) in exact r end).
Lemma q_xi9_reg_shortS_ok (k : nat) (Q : BinNums.Z) : q_xi9_reg_shortS k Q=lin3xi9_reg.shortS k Q.
Proof. unfold q_xi9_reg_shortS,lin3xi9_reg.shortS. cbv zeta. eqs ltac:(rewrite ?q_y03_num_leT_ok,?q_y03_num_gtT_ok,?q_y03_num_stopT_ok). Qed.
Definition q_xi9_reg_shT := ltac:(let b:=eval cbv delta [lin3xi9_reg.shT] in lin3xi9_reg.shT in let b:=eval pattern lin3xi9_reg.shortS,lin3y03_num.rootT,lin3xg0_reg.rowR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xi9_reg_shortS q_y03_num_rootT q_xg0_reg_rowR) in exact r end).
Lemma q_xi9_reg_shT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xi9_reg_shT n0 z r=lin3xi9_reg.shT n0 z r.
Proof. unfold q_xi9_reg_shT,lin3xi9_reg.shT. cbv zeta. eqs ltac:(rewrite ?q_xi9_reg_shortS_ok,?q_y03_num_rootT_ok,?q_xg0_reg_rowR_ok). Qed.

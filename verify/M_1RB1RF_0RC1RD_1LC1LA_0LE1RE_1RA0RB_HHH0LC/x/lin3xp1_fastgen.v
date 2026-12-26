(* lin3xp1_fastgen (written by work/lin3xg8/genfast.py): fast copies of the checkers lin3xp1_reg.oneAnyR.
   q_MODULE_NAME = the definition of lin3MODULE.NAME with the products, squares and powers of lin3xg8_pow; q_.._ok: it is EQUAL to the old one for all arguments.  2 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3w48_fast.
From L3 Require lin3xg0_reg.
From L3 Require lin3xp1_reg.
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
Definition q_xp1_reg_oneAnyT := ltac:(let b:=eval cbv delta [lin3xp1_reg.oneAnyT] in lin3xp1_reg.oneAnyT in let b:=eval pattern lin3y03_num.ltT,lin3y03_num.geT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_ltT q_y03_num_geT) in exact r end).
Lemma q_xp1_reg_oneAnyT_ok (k : nat) (Q : BinNums.Z) : q_xp1_reg_oneAnyT k Q=lin3xp1_reg.oneAnyT k Q.
Proof. unfold q_xp1_reg_oneAnyT,lin3xp1_reg.oneAnyT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_ltT_ok,?q_y03_num_geT_ok). Qed.
Definition q_xp1_reg_oneAnyR := ltac:(let b:=eval cbv delta [lin3xp1_reg.oneAnyR] in lin3xp1_reg.oneAnyR in let b:=eval pattern lin3xp1_reg.oneAnyT,lin3y03_num.rootT,lin3xg0_reg.rowR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xp1_reg_oneAnyT q_y03_num_rootT q_xg0_reg_rowR) in exact r end).
Lemma q_xp1_reg_oneAnyR_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xp1_reg_oneAnyR n0 z r=lin3xp1_reg.oneAnyR n0 z r.
Proof. unfold q_xp1_reg_oneAnyR,lin3xp1_reg.oneAnyR. cbv zeta. eqs ltac:(rewrite ?q_xp1_reg_oneAnyT_ok,?q_y03_num_rootT_ok,?q_xg0_reg_rowR_ok). Qed.

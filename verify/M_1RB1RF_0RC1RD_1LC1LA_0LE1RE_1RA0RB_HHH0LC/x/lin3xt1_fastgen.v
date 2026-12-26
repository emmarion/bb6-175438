(* lin3xt1_fastgen (written by work/lin3xg8/genfast.py): fast copies of the checkers lin3xt1_kid.kidHG.
   q_MODULE_NAME = the definition of lin3MODULE.NAME with the products, squares and powers of lin3xg8_pow; q_.._ok: it is EQUAL to the old one for all arguments.  1 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3ex4_kid.
From L3 Require lin3w48_c_w14_facts.
From L3 Require lin3w48_fast.
From L3 Require lin3xh1_reg.
From L3 Require lin3xt1_kid.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_gap.
From L3 Require lin3y03_level.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Definition q_xt1_kid_kidHG := ltac:(let b:=eval cbv delta [lin3xt1_kid.kidHG] in lin3xt1_kid.kidHG in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.ogapT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_y03_gap_ogapT) in exact r end).
Lemma q_xt1_kid_kidHG_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xt1_kid_kidHG n0 z r=lin3xt1_kid.kidHG n0 z r.
Proof. unfold q_xt1_kid_kidHG,lin3xt1_kid.kidHG. cbv zeta. eqs ltac:(rewrite ?q_y03_level_commonT_ok,?q_y03_gap_ogapT_ok). Qed.

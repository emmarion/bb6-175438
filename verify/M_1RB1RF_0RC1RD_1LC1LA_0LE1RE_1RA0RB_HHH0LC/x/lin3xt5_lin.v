(* lin3xt5_lin (written by work/lin3xt5/gen.py, from genfast.py): fast copies of the checkers lin3xf2_level.lineMF.
   n_MODULE_NAME = the definition of lin3MODULE.NAME with the row tests of lin3xt5_base / lin3xt5_line and the products of lin3xg8_pow; n_.._ok: it is EQUAL to the old one for all arguments.  3 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3ex6u_base.
From L3 Require lin3w48_c_y01g_num.
From L3 Require lin3w48_fast.
From L3 Require lin3xe1_wire.
From L3 Require lin3xe5_level.
From L3 Require lin3xe5_num.
From L3 Require lin3xf2_level.
From L3 Require lin3xf2_num.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_line.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xt5_line.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Definition n_xf2_num_rowsMF := ltac:(let b:=eval cbv delta [lin3xf2_num.rowsMF] in lin3xf2_num.rowsMF in let b:=eval pattern lin3xe5_num.numsF1 in b in match b with ?G _ => let r:=eval cbv beta in (G numsN1) in exact r end).
Lemma n_xf2_num_rowsMF_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : n_xf2_num_rowsMF ka M c X m hx qx D C Q=lin3xf2_num.rowsMF ka M c X m hx qx D C Q.
Proof. unfold n_xf2_num_rowsMF,lin3xf2_num.rowsMF. cbv zeta. eqs ltac:(rewrite ?numsN1_ok). Qed.
Definition n_xf2_level_baseMF := ltac:(let b:=eval cbv delta [lin3xf2_level.baseMF] in lin3xf2_level.baseMF in let b:=eval pattern lin3xe5_level.rootsT32,lin3xf2_num.rowsMF in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xe5_level_rootsT32 n_xf2_num_rowsMF) in exact r end).
Lemma n_xf2_level_baseMF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : n_xf2_level_baseMF N r=lin3xf2_level.baseMF N r.
Proof. unfold n_xf2_level_baseMF,lin3xf2_level.baseMF. cbv zeta. eqs ltac:(rewrite ?q_xe5_level_rootsT32_ok,?n_xf2_num_rowsMF_ok). Qed.
Definition n_xf2_level_lineMF := ltac:(let b:=eval cbv delta [lin3xf2_level.lineMF] in lin3xf2_level.lineMF in let b:=eval pattern lin3ex6u_base.stopT,lin3xf2_level.baseMF,lin3w48_c_y01g_num.fourT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT n_xf2_level_baseMF q_w48_c_y01g_num_fourT) in exact r end).
Lemma n_xf2_level_lineMF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : n_xf2_level_lineMF N r=lin3xf2_level.lineMF N r.
Proof. unfold n_xf2_level_lineMF,lin3xf2_level.lineMF. cbv zeta. eqs ltac:(rewrite ?q_ex6u_base_stopT_ok,?n_xf2_level_baseMF_ok,?q_w48_c_y01g_num_fourT_ok). Qed.

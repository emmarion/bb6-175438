(* lin3xt7_fast (written by work/lin3xg8/genfast.py): fast copies of the checkers lin3xt7_reg.occAnyT, lin3xt7_reg.fullRootT.
   q_MODULE_NAME = the definition of lin3MODULE.NAME with the products, squares and powers of lin3xg8_pow; q_.._ok: it is EQUAL to the old one for all arguments.  7 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3e27_geo.
From L3 Require lin3ex4_pass.
From L3 Require lin3w48_fast.
From L3 Require lin3xt7_reg.
From L3 Require lin3xt7_root.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_level.
From L3 Require lin3y03_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Definition q_xt7_reg_commonR := ltac:(let b:=eval cbv delta [lin3xt7_reg.commonR] in lin3xt7_reg.commonR in let b:=eval pattern lin3y03_num.stopT,lin3y03_level.rowsT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_level_rowsT) in exact r end).
Lemma q_xt7_reg_commonR_ok (n0 z : nat) (rt : bool) (r : lin3y03_level.RegLevel) : q_xt7_reg_commonR n0 z rt r=lin3xt7_reg.commonR n0 z rt r.
Proof. unfold q_xt7_reg_commonR,lin3xt7_reg.commonR. cbv zeta. eqs ltac:(rewrite ?q_y03_num_stopT_ok,?q_y03_level_rowsT_ok). Qed.
Definition q_xt7_root_dateT := ltac:(let b:=eval cbv delta [lin3xt7_root.dateT] in lin3xt7_root.dateT in let b:=eval pattern lin3y03_num.limitP,lin3y03_num.aboveP in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_limitP q_y03_num_aboveP) in exact r end).
Lemma q_xt7_root_dateT_ok (k : nat) (C : BinNums.Z) : q_xt7_root_dateT k C=lin3xt7_root.dateT k C.
Proof. unfold q_xt7_root_dateT,lin3xt7_root.dateT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_limitP_ok,?q_y03_num_aboveP_ok). Qed.
Definition q_xt7_root_occUpT := ltac:(let b:=eval cbv delta [lin3xt7_root.occUpT] in lin3xt7_root.occUpT in let b:=eval pattern lin3y03_num.underP in b in match b with ?G _ => let r:=eval cbv beta in (G q_y03_num_underP) in exact r end).
Lemma q_xt7_root_occUpT_ok (k : nat) (C : BinNums.Z) : q_xt7_root_occUpT k C=lin3xt7_root.occUpT k C.
Proof. unfold q_xt7_root_occUpT,lin3xt7_root.occUpT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_underP_ok). Qed.
Definition q_xt7_root_rootOccT := ltac:(let b:=eval cbv delta [lin3xt7_root.rootOccT] in lin3xt7_root.rootOccT in let b:=eval pattern lin3xt7_root.dateT,lin3xt7_root.occUpT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xt7_root_dateT q_xt7_root_occUpT) in exact r end).
Lemma q_xt7_root_rootOccT_ok (k : nat) (C : BinNums.Z) : q_xt7_root_rootOccT k C=lin3xt7_root.rootOccT k C.
Proof. unfold q_xt7_root_rootOccT,lin3xt7_root.rootOccT. cbv zeta. eqs ltac:(rewrite ?q_xt7_root_dateT_ok,?q_xt7_root_occUpT_ok). Qed.
Definition q_xt7_reg_occAnyT := ltac:(let b:=eval cbv delta [lin3xt7_reg.occAnyT] in lin3xt7_reg.occAnyT in let b:=eval pattern lin3xt7_reg.commonR,lin3xt7_root.rootOccT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xt7_reg_commonR q_xt7_root_rootOccT) in exact r end).
Lemma q_xt7_reg_occAnyT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xt7_reg_occAnyT n0 z r=lin3xt7_reg.occAnyT n0 z r.
Proof. unfold q_xt7_reg_occAnyT,lin3xt7_reg.occAnyT. cbv zeta. eqs ltac:(rewrite ?q_xt7_reg_commonR_ok,?q_xt7_root_rootOccT_ok). Qed.
Definition q_xt7_root_rootFullT := ltac:(let b:=eval cbv delta [lin3xt7_root.rootFullT] in lin3xt7_root.rootFullT in let b:=eval pattern lin3xt7_root.dateT,lin3y03_num.aboveP,lin3y03_num.classT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xt7_root_dateT q_y03_num_aboveP q_y03_num_classT) in exact r end).
Lemma q_xt7_root_rootFullT_ok (k : nat) (C : BinNums.Z) : q_xt7_root_rootFullT k C=lin3xt7_root.rootFullT k C.
Proof. unfold q_xt7_root_rootFullT,lin3xt7_root.rootFullT. cbv zeta. eqs ltac:(rewrite ?q_xt7_root_dateT_ok,?q_y03_num_aboveP_ok,?q_y03_num_classT_ok). Qed.
Definition q_xt7_reg_fullRootT := ltac:(let b:=eval cbv delta [lin3xt7_reg.fullRootT] in lin3xt7_reg.fullRootT in let b:=eval pattern lin3xt7_reg.commonR,lin3xt7_root.rootFullT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xt7_reg_commonR q_xt7_root_rootFullT) in exact r end).
Lemma q_xt7_reg_fullRootT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xt7_reg_fullRootT n0 z r=lin3xt7_reg.fullRootT n0 z r.
Proof. unfold q_xt7_reg_fullRootT,lin3xt7_reg.fullRootT. cbv zeta. eqs ltac:(rewrite ?q_xt7_reg_commonR_ok,?q_xt7_root_rootFullT_ok). Qed.

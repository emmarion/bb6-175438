(* lin3xs4_kidfast (written by work/lin3xg8/genfast.py): fast copies of the checkers lin3xs4_kid.kidProdT.
   q_MODULE_NAME = the definition of lin3MODULE.NAME with the products, squares and powers of lin3xg8_pow; q_.._ok: it is EQUAL to the old one for all arguments.  4 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3ex4_kid.
From L3 Require lin3w48_c_w14_facts.
From L3 Require lin3w48_fast.
From L3 Require lin3x92_level.
From L3 Require lin3xs4_kid.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_gap.
From L3 Require lin3y03_level.
From L3 Require lin3y03_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Definition q_xs4_kid_kidStopT := ltac:(let b:=eval cbv delta [lin3xs4_kid.kidStopT] in lin3xs4_kid.kidStopT in let b:=eval pattern lin3y03_gap.liftT,lin3x92_level.tollT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_gap_liftT q_x92_level_tollT) in exact r end).
Lemma q_xs4_kid_kidStopT_ok (k : nat) (s : lin3y03_num.stopKind) (Q : BinNums.Z) : q_xs4_kid_kidStopT k s Q=lin3xs4_kid.kidStopT k s Q.
Proof. unfold q_xs4_kid_kidStopT,lin3xs4_kid.kidStopT. cbv zeta. eqs ltac:(rewrite ?q_y03_gap_liftT_ok,?q_x92_level_tollT_ok). Qed.
Definition q_xs4_kid_kidFree := ltac:(let b:=eval cbv delta [lin3xs4_kid.kidFree] in lin3xs4_kid.kidFree in let b:=eval pattern lin3y03_gap.gapT in b in match b with ?G _ => let r:=eval cbv beta in (G q_y03_gap_gapT) in exact r end).
Lemma q_xs4_kid_kidFree_ok (k : nat) (r : lin3y03_level.RegLevel) : q_xs4_kid_kidFree k r=lin3xs4_kid.kidFree k r.
Proof. unfold q_xs4_kid_kidFree,lin3xs4_kid.kidFree. cbv zeta. eqs ltac:(rewrite ?q_y03_gap_gapT_ok). Qed.
Definition q_xs4_kid_kidOcc := ltac:(let b:=eval cbv delta [lin3xs4_kid.kidOcc] in lin3xs4_kid.kidOcc in let b:=eval pattern lin3y03_gap.ogapT,lin3w48_fast.cutE,lin3w48_fast.direct in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_gap_ogapT q_w48_fast_cutE q_w48_fast_direct) in exact r end).
Lemma q_xs4_kid_kidOcc_ok (k : nat) (r : lin3y03_level.RegLevel) : q_xs4_kid_kidOcc k r=lin3xs4_kid.kidOcc k r.
Proof. unfold q_xs4_kid_kidOcc,lin3xs4_kid.kidOcc. cbv zeta. eqs ltac:(rewrite ?q_y03_gap_ogapT_ok,?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok). Qed.
Definition q_xs4_kid_kidProdT := ltac:(let b:=eval cbv delta [lin3xs4_kid.kidProdT] in lin3xs4_kid.kidProdT in let b:=eval pattern lin3y03_level.commonT,lin3xs4_kid.kidStopT,lin3xs4_kid.kidFree,lin3xs4_kid.kidOcc in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_xs4_kid_kidStopT q_xs4_kid_kidFree q_xs4_kid_kidOcc) in exact r end).
Lemma q_xs4_kid_kidProdT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xs4_kid_kidProdT n0 z r=lin3xs4_kid.kidProdT n0 z r.
Proof. unfold q_xs4_kid_kidProdT,lin3xs4_kid.kidProdT. cbv zeta. eqs ltac:(rewrite ?q_y03_level_commonT_ok,?q_xs4_kid_kidStopT_ok,?q_xs4_kid_kidFree_ok,?q_xs4_kid_kidOcc_ok). Qed.

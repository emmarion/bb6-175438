(* lin3xu9_lpass: THE LINE'S STOP AS A FACTOR OF THE PRODUCT (lin3xs4_line.LinePass) for 352 < 15 A/X <= 511.17, and one thin branch `dropLineT` = this stop x lin3xs4_line.restT (root and rows, any proved rest).
   dropLineOver old: the same in front of any line checker, with soundness and keep theorem.  Mentions no margin / rOK / commonT.  Not a statement that the machine never halts. *)
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3ex6u_base lin3xs4_line.
From L3 Require Import lin3w48_fast.
From L3 Require lin3y01g_cap lin3xu9_line lin3w48_c_y01g_num lin3x32_frame.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Theorem line_drop_pass N Q : 9<=level N -> level N mod 4=1 -> lin3w48_c_y01g_num.turnT (level N) Q=true -> lin3xu9_line.dropT (level N) Q=true -> LinePass N.
Proof. intros K9 K41 Tu H. unfold LinePass. do 2 eexists. exact (lin3xu9_line.pass_drop N Q K9 Tu K41 H). Qed.
Definition dropLineT (N:nat) (r:LineLevel) : bool := lin3xu9_line.dropT (level N) (lQ r) &&& restT N r.
Theorem drop_line_level : levelSound dropLineT.
Proof.
 intros N r src dst0 Start Run En H. unfold dropLineT in H. apply lin3y01g_cap.lazy_and in H. destruct H as (P & T). destruct (rest_ok N r T) as (R & Tu & K9 & K41).
 exact (product_line N src dst0 (line_drop_pass N _ K9 K41 Tu P) R Start Run En).
Qed.
Definition dropLineOver (old:nat->LineLevel->bool) N r : bool := if dropLineT N r then true else old N r.
Theorem drop_line_over old : levelSound old -> levelSound (dropLineOver old).
Proof.
 intros O N r src dst0 Start Run En H. unfold dropLineOver in H. destruct (dropLineT N r) eqn:E;[exact (drop_line_level N r src dst0 Start Run En E)|exact (O N r src dst0 Start Run En H)].
Qed.
Theorem keep_drop_line old N r : old N r=true -> dropLineOver old N r=true.
Proof. intro H. unfold dropLineOver. rewrite H. destruct (dropLineT N r);reflexivity. Qed.

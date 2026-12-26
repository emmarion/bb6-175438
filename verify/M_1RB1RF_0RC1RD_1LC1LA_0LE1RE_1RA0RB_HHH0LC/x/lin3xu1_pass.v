From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3y01h_cap lin3ex6u_y01h_free lin3ex6u_base.
From L3 Require lin3w48_c_y01g_num lin3w48_c_y01h_three lin3x07_site lin3x07_cross lin3x07_short lin3x28_full lin3x31_line lin3x32_one lin3x32_frame lin3x38_three lin3xe1_wire lin3e395_band lin3v05_end lin3i22_rear lin3xe5_level lin3xg2_root lin3xk4_wide.
From L3 Require lin3xs4_line lin3xt6_lnum lin3ex6u_fast lin3xg2_branch lin3xg2_level lin3xg2_dates lin3xh4_pass lin3xi3_level lin3xi3_wake lin3xj2_pass lin3xm9_pass lin3xf3_level lin3xf3_olevel lin3xf3_qlevel.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
(* lin3xu1_pass (work/lin3xu1/gen_kid.py): THE LINE PRODUCT with one stop more: CrossThree over its whole range (lin3xt6_lnum.line_three_any).  N = INDEX = level - 4. *)
Definition passM (k:nat) (Q:Z) : bool := if lin3xs4_line.passAny k Q then true else lin3xt6_lnum.threeAnyT k Q.
Theorem pass_M N Q : 9<=level N -> level N mod 4=1 -> lin3w48_c_y01g_num.turnT (level N) Q=true -> passM (level N) Q=true -> lin3xs4_line.LinePass N.
Proof. intros K9 K41 T H. unfold passM in H. destruct (lin3xs4_line.passAny (level N) Q) eqn:E;[exact (lin3xs4_line.pass_any N Q K9 K41 T E)|exact (lin3xt6_lnum.line_three_any N Q K9 K41 T H)]. Qed.
Definition lineProdM (N:nat) (r:LineLevel) : bool := passM (level N) (lQ r) &&& lin3xs4_line.restT N r.
Theorem line_prod_M : lin3xg2_branch.levelSound lineProdM.
Proof.
 intros N r src dst0 Start Run En H. unfold lineProdM in H. apply lazy_and in H. destruct H as (P & T). destruct (lin3xs4_line.rest_ok N r T) as (R & Tu & K9 & K41).
 exact (lin3xs4_line.product_line N src dst0 (pass_M N _ K9 K41 Tu P) R Start Run En).
Qed.
Theorem keep_lineT N r : lin3xs4_line.lineProdT N r=true -> lineProdM N r=true.
Proof. intro H. unfold lin3xs4_line.lineProdT in H. apply lazy_and in H. destruct H as (P & T). unfold lineProdM,passM. rewrite P,T. reflexivity. Qed.
Definition lineProdMF (N:nat) (r:LineLevel) : bool := passM (level N) (lQ r) &&& lin3xs4_line.restF N r.
Theorem line_prodM_eq N r : lineProdMF N r=lineProdM N r.
Proof.
 unfold lineProdMF,lineProdM,lin3xs4_line.restF,lin3xs4_line.restT,lin3xf3_olevel.baseO,lin3xf3_qlevel.baseO,lin3xf3_level.baseX,lin3xg2_level.baseG.
 rewrite lin3xk4_wide.onRow_K. unfold lin3xf3_olevel.tableOF,lin3xf3_olevel.tableO,lin3xf3_qlevel.tableOF,lin3xf3_qlevel.tableO,lin3xf3_level.tableXF,lin3xf3_level.tableX.
 rewrite !lin3ex6u_fast.rows_l,lin3xf3_level.rows_x. reflexivity.
Qed.

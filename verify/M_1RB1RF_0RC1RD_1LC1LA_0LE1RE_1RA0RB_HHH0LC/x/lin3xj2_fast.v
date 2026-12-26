(* lin3xj2_fast: the branch leanLine with the products, squares and powers of lin3xg8_pow (copies q_.. of lin3xg8_line), EQUAL to it for all arguments.  By hand: the checker takes other checkers as arguments. *)
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3e221_loop lin3ex6u_base lin3w48_c_y01g_num lin3xe1_wire lin3xe5_level lin3xg2_dates lin3xg2_level lin3xj2_pass lin3xj2_wide.
From L3 Require Import lin3xg8_line lin3xg8_pow lin3xg8_tac.
Local Open Scope Z_scope.
Definition leanTestQ := ltac:(let b:=eval cbv delta [lin3xj2_pass.fourLeanT] in lin3xj2_pass.fourLeanT in let b:=eval pattern lin3w48_c_y01g_num.underT,lin3w48_c_y01g_num.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underT q_w48_c_y01g_num_overT) in exact r end).
Lemma leanTestQ_ok k Q : leanTestQ k Q=lin3xj2_pass.fourLeanT k Q.
Proof. unfold leanTestQ,lin3xj2_pass.fourLeanT. rewrite q_w48_c_y01g_num_underT_ok,q_w48_c_y01g_num_overT_ok. reflexivity. Qed.
Definition leanLineQ (N:nat) (r:lin3ex6u_base.LineLevel) : bool := match lin3ex6u_base.lS r with
 | lin3ex6u_base.CrossFour => if leanTestQ (lin3e221_loop.level N) (lin3ex6u_base.lQ r) then q_xg2_level_baseG (lin3xg2_dates.onRow q_xg2_dates_rowsDF) q_xe5_level_rootT32 N (lin3xe1_wire.asPass r) else false
 | _ => false end.
Theorem leanLineQ_eq N r : leanLineQ N r=lin3xj2_wide.leanLine N r.
Proof.
 rewrite <-lin3xj2_wide.leanLine_eq. unfold leanLineQ,lin3xj2_wide.leanLineF,lin3xj2_wide.fourLeanG.
 rewrite leanTestQ_ok,(q_xg2_level_baseG_ok _ (lin3xg2_dates.onRow lin3xg2_dates.rowsDF) _ lin3xe5_level.rootT32 (onRow_ext _ _ q_xg2_dates_rowsDF_ok) q_xe5_level_rootT32_ok). reflexivity.
Qed.
Theorem leanLine_by N r : leanLineQ N r=true -> lin3xj2_wide.leanLine N r=true. Proof. rewrite leanLineQ_eq. exact (fun H=>H). Qed.

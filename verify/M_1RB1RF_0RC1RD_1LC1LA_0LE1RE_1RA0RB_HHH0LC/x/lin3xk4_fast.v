(* lin3xk4_fast: priceLine with the products, squares and powers of lin3xg8_pow (copies q_.. of lin3xg8_line), EQUAL to it for all arguments.  By hand, as lin3xj2_fast. *)
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3e221_loop lin3ex6u_base lin3w48_fast lin3ex6u_fast lin3xe5_num lin3w48_c_y01g_num lin3xe1_wire lin3xe5_level lin3xg2_dates lin3xg2_level lin3xg2_branch lin3xg2_wide lin3xh4_pass lin3xh4_wide lin3xi3_level lin3xj2_pass lin3xj2_wide lin3xj2_fast lin3xk4_wide.
From L3 Require Import lin3xg8_reg lin3xg8_line lin3xg8_pow lin3xg8_tac.
Local Open Scope Z_scope.
Definition numsKQ := ltac:(let b:=eval cbv delta [lin3xk4_wide.numsKF] in lin3xk4_wide.numsKF in let b:=eval pattern lin3w48_fast.table,lin3w48_fast.getE,lin3ex6u_fast.tightE,lin3xe5_num.cutF1 in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_table q_w48_fast_getE q_ex6u_fast_tightE q_xe5_num_cutF1) in exact r end).
Lemma numsKQ_ok ka M c X m hx qx D : numsKQ ka M c X m hx qx D=lin3xk4_wide.numsKF ka M c X m hx qx D.
Proof. unfold numsKQ,lin3xk4_wide.numsKF. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_table_ok,?q_w48_fast_getE_ok,?q_ex6u_fast_tightE_ok,?q_xe5_num_cutF1_ok). Qed.
Definition rowsKQ := ltac:(let b:=eval cbv delta [lin3xk4_wide.rowsKF] in lin3xk4_wide.rowsKF in let b:=eval pattern lin3xk4_wide.numsKF in b in match b with ?G _ => let r:=eval cbv beta in (G numsKQ) in exact r end).
Lemma rowsKQ_ok ka M c X m hx qx D C Q : rowsKQ ka M c X m hx qx D C Q=lin3xk4_wide.rowsKF ka M c X m hx qx D C Q.
Proof. unfold rowsKQ,lin3xk4_wide.rowsKF. cbv zeta. eqs ltac:(rewrite ?numsKQ_ok). Qed.
Local Notation tabQ := (lin3xg2_dates.onRow rowsKQ).
Local Notation tabF := (lin3xg2_dates.onRow lin3xk4_wide.rowsKF).
Local Notation rootQ := q_xe5_level_rootT32.
Lemma tabQ_ok N r : tabQ N r=tabF N r. Proof. exact (onRow_ext _ _ rowsKQ_ok N r). Qed.
Definition priceLineQ (N:nat) (r:lin3ex6u_base.LineLevel) : bool :=
 if lin3xg2_branch.extG lin3xg2_wide.mergeSel (fun r=>r) q_xg2_wide_mergeB tabQ (q_xg2_level_lineG tabQ rootQ) N r then true else
 if (match lin3ex6u_base.lS r with lin3ex6u_base.MergeShort | lin3ex6u_base.MergeFull => if lin3xh4_pass.shortT2 (lin3e221_loop.level N) (lin3ex6u_base.lQ r) then q_xg2_level_baseG tabQ rootQ N r else false | _ => false end) then true else
 if (match lin3ex6u_base.lS r with lin3ex6u_base.CrossFour => if lin3xj2_fast.leanTestQ (lin3e221_loop.level N) (lin3ex6u_base.lQ r) then q_xg2_level_baseG tabQ rootQ N (lin3xe1_wire.asPass r) else false | _ => false end) then true else
 match lin3ex6u_base.lS r with lin3ex6u_base.MergeLift => if lin3xi3_level.collT (lin3e221_loop.level N) (lin3ex6u_base.lQ r) then q_xg2_level_baseG tabQ rootQ N (lin3xe1_wire.asPass r) else false | _ => false end.
Theorem priceLineQ_eq N r : priceLineQ N r=lin3xk4_wide.priceLine N r.
Proof.
 rewrite <-lin3xk4_wide.priceLine_eq.
 unfold priceLineQ,lin3xk4_wide.priceLineF,lin3xk4_wide.stopsG,lin3xk4_wide.dateG,lin3xh4_wide.shortG,lin3xj2_wide.fourLeanG,lin3xk4_wide.collG,lin3xg2_branch.extG.
 rewrite q_xg2_wide_mergeB_ok,tabQ_ok,(q_xg2_level_lineG_ok tabQ tabF rootQ lin3xe5_level.rootT32 tabQ_ok q_xe5_level_rootT32_ok),
  !(q_xg2_level_baseG_ok tabQ tabF rootQ lin3xe5_level.rootT32 tabQ_ok q_xe5_level_rootT32_ok),lin3xj2_fast.leanTestQ_ok. reflexivity.
Qed.
Theorem priceLine_by N r : priceLineQ N r=true -> lin3xk4_wide.priceLine N r=true. Proof. rewrite priceLineQ_eq. exact (fun H=>H). Qed.

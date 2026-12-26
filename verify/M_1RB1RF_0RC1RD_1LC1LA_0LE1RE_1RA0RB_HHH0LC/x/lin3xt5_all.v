From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3e221_loop lin3ex6u_base lin3xe1_wire lin3xe5_level lin3xg2_dates lin3xg2_level lin3xg2_branch lin3xg2_wide lin3xh4_pass lin3xh4_wide lin3xi3_level lin3xj2_pass lin3xj2_wide lin3xj2_fast lin3xk4_wide lin3xk4_fast lin3xk6_fast lin3xk6_level.
From L3 Require lin3xd8_reg lin3xe2_reg lin3xh0_reg lin3xh0_line lin3xk0_kid lin3xj5_kid lin3xm2_reg lin3xm2_line lin3xm2_fast lin3xs3_fast lin3xr3_fast lin3xp0_fast lin3xo1_fast lin3xn0_fastw lin3xq3_fastgen lin3xq9_fastgen lin3xp7_fastgen lin3xp1_fastgen lin3xp0_fastgen lin3xm8_fastgen lin3xn0_fast lin3xj5_fast lin3xm8_reg lin3xm9_pass lin3xm9_wide lin3xm9_fast lin3xn0_reg lin3xo1_reg lin3xp0_reg lin3xp1_reg lin3xp7_reg lin3xq3_reg lin3xq9_reg lin3xr3_reg lin3xs3_reg lin3y04_level.
From L3 Require lin3xg8_fast lin3xh0_fast lin3xh0_fastgen lin3xm2_fastgen lin3xt5_reg lin3xt5_regs lin3xt5_lins lin3xt5_line lin3ya2_numsk.
From L3 Require Import lin3xg8_reg lin3xg8_line lin3xg8_pow lin3xg8_tac.
(* lin3xt5_all: the merged checkers allR9 (regular, child) and allL4 (line) with the row tests in base-two logarithms, EQUAL to them for all arguments (written by work/lin3xt5/mkall.py). *)
Section Reg.
Import lin3e221_loop lin3xh0_reg.
Local Open Scope nat_scope.
Definition regN (n0 z:nat) (r:lin3y03_level.RegLevel) : bool :=
 if lin3xt5_regs.n_xq3_reg_kidZ n0 z r then true else if lin3xt5_regs.n_xq9_reg_foldWideR n0 z r then true else if lin3xt5_regs.n_xp7_reg_highGoneT n0 z r then true else if lin3xt5_regs.n_xp1_reg_oneAnyR n0 z r then true
 else if lin3xt5_regs.n_xp0_reg_threeWideR n0 z r then true else if lin3xt5_regs.n_xm8_reg_twoLeanR n0 z r then true else if lin3xt5_regs.n_xn0_reg_leanF n0 z r then true
 else if Nat.eqb (level (S n0) mod 4) 0 then
  (if lin3xt5_regs.n_xk0_kid_kidL n0 z r then true else if lin3xt5_regs.n_xj5_kid_kidH n0 z r then true else if lin3xt5_regs.n_xh0_reg_newK n0 z r then true else lin3xt5_reg.n_xd8_reg_allR n0 z r)
 else (if lin3xt5_regs.n_xi2_reg_zeroLevelT n0 z r then true else if lin3xt5_regs.n_xh0_reg_newR n0 z r then true else lin3xt5_reg.n_xd8_reg_allR n0 z r).
Definition allR9N (n0 z:nat) (t:anyLevel) : bool := match t with Reg r => regN n0 z r | _ => lin3xh0_fast.allR2q n0 z t end.
Theorem allR9N_eq n0 z t : allR9N n0 z t=lin3xs3_reg.allR9 n0 z t.
Proof.
 rewrite <-lin3xs3_fast.allR9_eq. unfold lin3xs3_fast.allR9q,lin3xr3_fast.allR7q,lin3xp0_fast.allR6q,lin3xo1_fast.allR5q,lin3xn0_fastw.allR4q,lin3xm2_fast.allR3q,lin3xm2_fast.allCq.
 destruct t as [r|r|r];unfold allR9N;[|destruct (Nat.eqb (level (S n0) mod 4) 0);reflexivity|destruct (Nat.eqb (level (S n0) mod 4) 0);reflexivity].
 unfold regN,lin3xh0_fast.allR2q.
 rewrite lin3xt5_regs.n_xq3_reg_kidZ_ok,lin3xt5_regs.n_xq9_reg_foldWideR_ok,lin3xt5_regs.n_xp7_reg_highGoneT_ok,lin3xt5_regs.n_xp1_reg_oneAnyR_ok,lin3xt5_regs.n_xp0_reg_threeWideR_ok,lin3xt5_regs.n_xm8_reg_twoLeanR_ok,lin3xt5_regs.n_xn0_reg_leanF_ok,
  lin3xt5_regs.n_xk0_kid_kidL_ok,lin3xt5_regs.n_xj5_kid_kidH_ok,lin3xt5_regs.n_xh0_reg_newK_ok,lin3xt5_regs.n_xi2_reg_zeroLevelT_ok,lin3xt5_regs.n_xh0_reg_newR_ok,lin3xt5_reg.n_xd8_reg_allR_ok.
 rewrite lin3xq3_fastgen.q_xq3_reg_kidZ_ok,lin3xq9_fastgen.q_xq9_reg_foldWideR_ok,lin3xp7_fastgen.q_xp7_reg_highGoneT_ok,lin3xp1_fastgen.q_xp1_reg_oneAnyR_ok,lin3xp0_fastgen.q_xp0_reg_threeWideR_ok,lin3xm8_fastgen.q_xm8_reg_twoLeanR_ok,lin3xn0_fast.q_xn0_reg_leanF_ok,
  lin3xm2_fastgen.q_xk0_kid_kidL_ok,lin3xj5_fast.q_xj5_kid_kidH_ok,lin3xh0_fastgen.q_xh0_reg_newK_ok,lin3xm2_fastgen.q_xi2_reg_zeroLevelT_ok,lin3xh0_fastgen.q_xh0_reg_newR_ok,lin3xg8_fast.allR_eq.
 destruct (Nat.eqb (level (S n0) mod 4) 0);reflexivity.
Qed.
Theorem allR9_by n0 z t : allR9N n0 z t=true -> lin3xs3_reg.allR9 n0 z t=true. Proof. rewrite allR9N_eq. exact (fun H=>H). Qed.
End Reg.
Local Open Scope Z_scope.
Definition rowsKN := ltac:(let b:=eval cbv delta [lin3xk4_wide.rowsKF] in lin3xk4_wide.rowsKF in let b:=eval pattern lin3xk4_wide.numsKF in b in match b with ?G _ => let r:=eval cbv beta in (G lin3ya2_numsk.numsKN) in exact r end).
Lemma rowsKN_ok ka M c X m hx qx D C Q : rowsKN ka M c X m hx qx D C Q=lin3xk4_wide.rowsKF ka M c X m hx qx D C Q.
Proof. unfold rowsKN,lin3xk4_wide.rowsKF. cbv zeta. eqs ltac:(rewrite ?lin3ya2_numsk.numsKN_ok). Qed.
Local Notation tabN := (lin3xg2_dates.onRow rowsKN).
Local Notation tabF := (lin3xg2_dates.onRow lin3xk4_wide.rowsKF).
Local Notation rootQ := q_xe5_level_rootT32.
Lemma tabN_ok N r : tabN N r=tabF N r. Proof. exact (onRow_ext _ _ rowsKN_ok N r). Qed.
Definition priceLineN (N:nat) (r:lin3ex6u_base.LineLevel) : bool :=
 if lin3xg2_branch.extG lin3xg2_wide.mergeSel (fun r=>r) q_xg2_wide_mergeB tabN (q_xg2_level_lineG tabN rootQ) N r then true else
 if (match lin3ex6u_base.lS r with lin3ex6u_base.MergeShort | lin3ex6u_base.MergeFull => if lin3xh4_pass.shortT2 (lin3e221_loop.level N) (lin3ex6u_base.lQ r) then q_xg2_level_baseG tabN rootQ N r else false | _ => false end) then true else
 if (match lin3ex6u_base.lS r with lin3ex6u_base.CrossFour => if lin3xj2_fast.leanTestQ (lin3e221_loop.level N) (lin3ex6u_base.lQ r) then q_xg2_level_baseG tabN rootQ N (lin3xe1_wire.asPass r) else false | _ => false end) then true else
 match lin3ex6u_base.lS r with lin3ex6u_base.MergeLift => if lin3xi3_level.collT (lin3e221_loop.level N) (lin3ex6u_base.lQ r) then q_xg2_level_baseG tabN rootQ N (lin3xe1_wire.asPass r) else false | _ => false end.
Theorem priceLineN_eq N r : priceLineN N r=lin3xk4_wide.priceLine N r.
Proof.
 rewrite <-lin3xk4_wide.priceLine_eq.
 unfold priceLineN,lin3xk4_wide.priceLineF,lin3xk4_wide.stopsG,lin3xk4_wide.dateG,lin3xh4_wide.shortG,lin3xj2_wide.fourLeanG,lin3xk4_wide.collG,lin3xg2_branch.extG.
 rewrite q_xg2_wide_mergeB_ok,tabN_ok,(q_xg2_level_lineG_ok tabN tabF rootQ lin3xe5_level.rootT32 tabN_ok q_xe5_level_rootT32_ok),
  !(q_xg2_level_baseG_ok tabN tabF rootQ lin3xe5_level.rootT32 tabN_ok q_xe5_level_rootT32_ok),lin3xj2_fast.leanTestQ_ok. reflexivity.
Qed.
Definition twoLineN (N:nat) (r:lin3ex6u_base.LineLevel) : bool := match lin3ex6u_base.lS r with
 | lin3ex6u_base.CrossTwo => if lin3xm9_fast.twoTestQ (lin3e221_loop.level N) (lin3ex6u_base.lQ r) then q_xg2_level_baseG (lin3xg2_dates.onRow rowsKN) q_xe5_level_rootT32 N r else false
 | _ => false end.
Theorem twoLineN_eq N r : twoLineN N r=lin3xm9_wide.twoLine N r.
Proof.
 rewrite <-lin3xm9_wide.twoLine_eq. unfold twoLineN,lin3xm9_wide.twoLineF,lin3xm9_wide.twoLeanG.
 rewrite lin3xm9_fast.twoTestQ_ok,(q_xg2_level_baseG_ok _ (lin3xg2_dates.onRow lin3xk4_wide.rowsKF) _ lin3xe5_level.rootT32 tabN_ok q_xe5_level_rootT32_ok). reflexivity.
Qed.
Definition lineN (N:nat) (r:lin3ex6u_base.LineLevel) : bool :=
 if lin3xt5_lins.n_xg2_wide_lineWideF N r then true else if twoLineN N r then true else if priceLineN N r then true else if lin3xt5_lins.n_xj2_wide_leanLineF N r then true
 else if lin3xt5_lins.n_xh0_line_lineAny N r then true else if lin3xm2_fastgen.q_xi3_level_collSF N r then true else lin3xm2_fast.rowLq N r.
Lemma wide_any N r : (if lin3xg2_wide.lineWideF N r then true else lin3xh0_line.lineAny N r)=lin3xh0_line.lineAny N r.
Proof. unfold lin3xh0_line.lineAny. repeat match goal with |- context[if ?b then true else _] => destruct b end;reflexivity. Qed.
Definition allL4N (N:nat) (t:lin3xh0_line.anyLine) : bool := match t with lin3xh0_line.Line r => lineN N r | lin3xh0_line.Occ _ => lin3xm2_fast.allL3q N t end.
Theorem allL4N_eq N t : allL4N N t=lin3xm9_wide.allL4 N t.
Proof.
 destruct t as [r|r];cbn [allL4N lin3xm9_wide.allL4];[|exact (lin3xm2_fast.allL3_eq N (lin3xh0_line.Occ r))].
 unfold lineN,lin3xm9_wide.twoOver,lin3xm2_line.lineAll,lin3xk6_level.rowOver,lin3xk4_wide.priceOver,lin3xj2_wide.leanOver,lin3xm2_line.collOver.
 rewrite twoLineN_eq,lin3xm2_fast.rowL_eq,priceLineN_eq,lin3xt5_lins.n_xj2_wide_leanLineF_ok,lin3xj2_wide.leanLine_eq,lin3xm2_fastgen.q_xi3_level_collSF_ok,lin3xi3_level.collS_eq,lin3xt5_lins.n_xh0_line_lineAny_ok,lin3xt5_lins.n_xg2_wide_lineWideF_ok,<-(wide_any N r).
 generalize (lin3xg2_wide.lineWideF N r) (lin3xh0_line.lineAny N r). intros w a.
 repeat match goal with |- context[if ?b then true else _] => destruct b end;reflexivity.
Qed.
Theorem allL4_by N t : allL4N N t=true -> lin3xm9_wide.allL4 N t=true. Proof. rewrite allL4N_eq. exact (fun H=>H). Qed.

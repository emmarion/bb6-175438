From L3 Require Import lin3ex6u_base.
From L3 Require lin3xg2_level lin3xg2_dates lin3xe5_level lin3xh4_pass lin3xh4_wide lin3xg8_line.
(* lin3xh0_short: the fast form of lin3xh4's short-merge stop, by hand (its shortG takes the row and root checkers as arguments); rows, root and turn tests are lin3xg8's fast copies *)
Definition shortLineq (N:nat) (r:LineLevel) : bool := match lS r with
 | MergeShort | MergeFull => if lin3xh4_pass.shortT2 (lin3e221_loop.level N) (lQ r)
   then lin3xg8_line.q_xg2_level_baseG (lin3xg2_dates.onRow lin3xg8_line.q_xg2_dates_rowsDF) lin3xg8_line.q_xe5_level_rootT32 N r else false
 | _ => false end.
Theorem shortLineq_ok N r : shortLineq N r=lin3xh4_wide.shortLineF N r.
Proof.
 unfold shortLineq,lin3xh4_wide.shortLineF,lin3xh4_wide.shortG.
 rewrite (lin3xg8_line.q_xg2_level_baseG_ok _ (lin3xg2_dates.onRow lin3xg2_dates.rowsDF) _ lin3xe5_level.rootT32
   (lin3xg8_line.onRow_ext _ _ lin3xg8_line.q_xg2_dates_rowsDF_ok) lin3xg8_line.q_xe5_level_rootT32_ok). reflexivity.
Qed.

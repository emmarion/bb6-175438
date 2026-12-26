From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3r19_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e16_turn lin3e35_kap lin3e35_cst lin3e35_hcr lin3e35_size.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma branch_low k s r :
 let P:=PK k in let X:=4^Z.of_nat P in
 (3<=k)%nat -> (s<=2*LpN (S P))%N ->
 Z.of_N (bOf (S P) s)=KR P-4*r ->
 16*X<4*r -> 12*Z.of_nat P+16+4*r<=24*X ->
 (2<=s<=LpN (S P))%N.
Proof.
 intros P X K S0 B L H.
 pose proof (bOf_psi _ _ S0) as E. rewrite B in E.
 pose proof (psiO_L1_gen P) as W.
 unfold P in E,W. rewrite (psiO_K k K),uE_zero,(cQ_K k K),(KR_K k K) in E.
 rewrite (kap1_K k K) in W. fold P in E,W.
 pose proof (pow4_L P) as R. rewrite Nat2Z.inj_succ,Z.pow_succ_r in R by lia. fold X in R.
 pose proof (LpN_S P) as LL.
 split.
 - unfold psi at 1 in E. lia.
 - destruct (N.le_gt_cases s (LpN (S P))) as [D|D];[exact D|].
   pose proof (psi_mono (FO (S P) tE) s (s-(LpN (S P)+1)) (or_introl eq_refl) S0 ltac:(lia)) as M.
   replace (s-(s-(LpN (S P)+1)))%N with (LpN (S P)+1)%N in M by lia. lia.
Qed.

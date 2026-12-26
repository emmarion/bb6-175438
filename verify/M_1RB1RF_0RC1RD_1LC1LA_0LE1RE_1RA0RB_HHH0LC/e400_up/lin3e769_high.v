From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3t_round lin3b1_jump lin3r19_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e16_turn lin3e35_kap lin3e35_hcr lin3e35_size lin3e38_sz lin3e767_shift.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition upperSlot P x := 0<=x /\ 12*Z.of_nat P+16+4*x<=6*4^Z.of_nat P.
Definition oneBand P x := upperSlot P x \/ shiftedPrice P x.
Lemma one_bounds P x : RegSz P -> oneBand P x ->
 x<=AP P /\ 12*Z.of_nat P+16+4*x<=22*4^Z.of_nat P.
Proof.
 intros S0 B. destruct B as [[L H]|G];[|exact (conj (under_AP _ _ S0 G) (proj2 G))].
 rewrite (AP_R P S0). pose proof (pow4_L P) as F.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in F by lia.
 pose proof (LpN_lin P). pose proof (proj1 S0). lia.
Qed.
Lemma upper_index P s r (e:N) :
 let X:=4^Z.of_nat P in
 RegSz P -> (e<=100)%N -> (s<=2*LpN (S P))%N ->
 Z.of_N (bOf (S P) s)=KR P-4*r+4-Z.of_N e ->
 upperSlot P r ->
 (LpN (S P)+2<=s)%N.
Proof.
 intros X K Small S0 B [L H].
 pose proof (bOf_psi _ _ S0) as E. rewrite B in E.
 pose proof (psiO_L1_gen P) as W.
 rewrite (psiO_R P K),uE_zero,(cQ_R P K),(KR_R P K) in E.
 rewrite (proj1 (proj2 (proj2 (proj2 K)))) in W.
 pose proof (pow4_L P) as R. rewrite Nat2Z.inj_succ,Z.pow_succ_r in R by lia. fold X in R.
 pose proof (LpN_S P) as LL.
 destruct (N.le_gt_cases (LpN (S P)+2) s) as [A|A];[exact A|].
 pose proof (psi_mono (FO (S P) tE) (LpN (S P)+1) (LpN (S P)+1-s)
   (or_introl eq_refl) ltac:(change (LpN (S P)+1<=2*LpN (S P))%N;lia) ltac:(lia)) as M.
 replace (LpN (S P)+1-(LpN (S P)+1-s))%N with s in M by lia.
 fold X in H. pose proof (proj1 K). lia.
Qed.

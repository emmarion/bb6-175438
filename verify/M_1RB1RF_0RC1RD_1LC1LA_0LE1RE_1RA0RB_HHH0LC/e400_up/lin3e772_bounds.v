From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3b1_jump lin3r13_psi lin3e9_unit lin3e9_inv lin3e16_turn lin3e35_kap lin3e35_hcr lin3e38_sz lin3e772_index.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition mergeRange P e x :=
 let A:=chargeAt P x in let X:=4^Z.of_nat P in
 15*A<=112*X \/ (edgeAt P e<A /\ 15*A<=352*X).
Lemma below_ceiling P e x : RegSz P -> mergeRange P e x ->
 x<=AP P.
Proof.
 intros R M. unfold mergeRange,chargeAt in M. cbv zeta in M.
 rewrite AP_R by exact R. pose proof (pow4_L P) as E.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 pose proof (proj1 R). pose proof (LpN_lin P). lia.
Qed.
Lemma low_two P s x e :
 RegSz P -> (e<=100)%N -> (s<=2*LpN (S P))%N ->
 Z.of_N (bOf (S P) s)=KR P-4*x+4-Z.of_N e ->
 15*chargeAt P x<=352*4^Z.of_nat P -> (2<=s)%N.
Proof.
 intros K Small S0 B H. unfold chargeAt in H.
 pose proof (bOf_psi _ _ S0) as E. rewrite B in E.
 rewrite (psiO_R P K),uE_zero,(cQ_R P K),(KR_R P K) in E.
 pose proof (pow4_L P) as R. rewrite Nat2Z.inj_succ,Z.pow_succ_r in R by lia.
 pose proof (proj1 K). pose proof (LpN_lin P). unfold psi at 1 in E. lia.
Qed.
Lemma in_range P s x e :
 let hb:=(LpN (S P) <? s)%N in
 let rho:=(if hb then s-LpN (S P)-1 else s-1)%N in
 RegSz P -> (e<=100)%N -> (s<=2*LpN (S P))%N ->
 Z.of_N (bOf (S P) s)=KR P-4*x+4-Z.of_N e ->
 0<=x -> mergeRange P e x ->
 (1<=rho<LpN (S P))%N /\
 0<=budgetAt P hb x /\ 15*budgetAt P hb x<=112*4^Z.of_nat P.
Proof.
 intros hb rho K Small S0 B Pos C.
 destruct (bank_comparison _ _ _ _ K S0 B) as [Lo Hi].
 pose proof (proj1 K) as Large.
 assert (U:0<4^Z.of_nat P) by (apply Z.pow_pos_nonneg;lia).
 assert (Edge:16*4^Z.of_nat P<edgeAt P e) by (unfold edgeAt;lia).
 unfold mergeRange in C. cbv zeta in C.
 unfold rho,budgetAt,hb. destruct (N.ltb_spec (LpN (S P)) s) as [H|H].
 - assert (A:15*chargeAt P x<=112*4^Z.of_nat P) by (specialize (Hi ltac:(lia));lia).
   assert (J:(LpN (S P)+2<=s)%N).
   { destruct (N.le_gt_cases s (LpN (S P)+1));[specialize (Lo ltac:(lia))|];lia. }
   unfold chargeAt in *. lia.
 - specialize (Lo ltac:(lia)). pose proof (low_two P s x e K Small S0 B ltac:(lia)). lia.
Qed.

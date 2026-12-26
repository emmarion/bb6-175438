From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3r19_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e16_turn lin3e35_hcr lin3e35_size lin3e38_sz lin3e702_origin lin3e772_res.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition chargeAt P x := 12*Z.of_nat P+16+4*x.
Definition edgeAt P (e:N) := 16*4^Z.of_nat P+3*Z.of_nat P-Z.of_N e.
Definition budgetAt P (hb:bool) x :=
 chargeAt P x - (if hb then 0 else 16*4^Z.of_nat P).
Lemma bank_offset P hb x : RegSz P -> offset P hb (KR P) x=budgetAt P hb x.
Proof.
 intro R. unfold offset,budgetAt,chargeAt.
 destruct hb;[rewrite D0_R by exact R;ring|].
 pose proof (D0_R _ R). rewrite origin_shift.
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by lia.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in H by lia. lia.
Qed.
Lemma between P s x e :
 RegSz P -> (s<=2*LpN (S P))%N ->
 Z.of_N (bOf (S P) s)=KR P-4*x+4-Z.of_N e ->
 psi (FO (S P) tE) s-psi (FO (S P) tE) (LpN (S P)+1)=edgeAt P e-chargeAt P x.
Proof.
 intros K S0 B. unfold edgeAt,chargeAt.
 pose proof (bOf_psi _ _ S0) as E. rewrite B in E.
 pose proof (psiO_L1_gen P) as W.
 rewrite (psiO_R P K),uE_zero,(cQ_R P K),(KR_R P K) in E.
 rewrite (proj1 (proj2 (proj2 (proj2 K)))) in W.
 pose proof (pow4_L P) as R. rewrite Nat2Z.inj_succ,Z.pow_succ_r in R by lia.
 pose proof (LpN_S P) as LL.
 lia.
Qed.
Lemma bank_comparison P s x e :
 RegSz P -> (s<=2*LpN (S P))%N ->
 Z.of_N (bOf (S P) s)=KR P-4*x+4-Z.of_N e ->
 ((s<=LpN (S P)+1)%N -> edgeAt P e<=chargeAt P x) /\
 ((LpN (S P)+1<=s)%N -> chargeAt P x<=edgeAt P e).
Proof.
 intros R S0 B. pose proof (between _ _ _ _ R S0 B) as E.
 pose proof (LpN_pos (S P)). split;intro Hs.
 - pose proof (psi_mono (FO (S P) tE) (LpN (S P)+1) (LpN (S P)+1-s)
   (or_introl eq_refl) ltac:(change (LpN (S P)+1<=2*LpN (S P))%N;lia) ltac:(lia)) as M.
   replace (LpN (S P)+1-(LpN (S P)+1-s))%N with s in M by lia. lia.
 - pose proof (psi_mono (FO (S P) tE) s (s-(LpN (S P)+1)) (or_introl eq_refl) S0 ltac:(lia)) as M.
   replace (s-(s-(LpN (S P)+1)))%N with (LpN (S P)+1)%N in M by lia. lia.
Qed.

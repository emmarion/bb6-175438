(* 1 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e35_to_e702_origin e37_to_e127_toti e9_to_e16_pi r_to_t_count.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e772_index.
Import lin3t_round lin3b1_jump lin3r13_psi lin3r19_jump lin3s7_blk lin3e9_unit lin3e16_turn lin3e35_hcr lin3e35_size lin3e38_sz.
Definition chargeAt P x := 12*Z.of_nat P+16+4*x.
Definition edgeAt P (e:N) := 16*4^Z.of_nat P+3*Z.of_nat P-Z.of_N e.
Lemma between P s x e :
 RegSz P -> (s<=2*LpN (S P))%N ->
 Z.of_N (bOf (S P) s)=KR P-4*x+4-Z.of_N e ->
 psi (FO (S P) tE) s-psi (FO (S P) tE) (LpN (S P)+1)=edgeAt P e-chargeAt P x.
Proof.
 intros K S0 B. unfold edgeAt,chargeAt.
 pose proof (bOf_psi _ _ S0) as E. rewrite B in E.
 pose proof (psiO_L1_gen P) as W.
 rewrite (psiO_R P K),(cQ_R P K),(KR_R P K) in E.
 rewrite (proj1 (proj2 (proj2 (proj2 K)))) in W.
 pose proof (pow4_L P) as R. rewrite Nat2Z.inj_succ,Z.pow_succ_r in R by lia.
 pose proof (LpN_S P) as LL.
 lia.
Qed.
Lemma bank_comparison P s x e :
 RegSz P -> (s<=2*LpN (S P))%N ->
 Z.of_N (bOf (S P) s)=KR P-4*x+4-Z.of_N e ->
 (LpN (S P)+1<=s)%N -> chargeAt P x<=edgeAt P e.
Proof.
 intros R S0 B Hs. pose proof (between _ _ _ _ R S0 B) as E. pose proof (LpN_pos (S P)).
 pose proof (psi_mono (FO (S P) tE) s (s-(LpN (S P)+1)) (or_introl eq_refl) S0 ltac:(lia)) as M.
 replace (s-(s-(LpN (S P)+1)))%N with (LpN (S P)+1)%N in M by lia. lia.
Qed.
End lin3e772_index.

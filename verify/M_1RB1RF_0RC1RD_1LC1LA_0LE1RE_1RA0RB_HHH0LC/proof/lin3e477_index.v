From L3 Require Import e137_to_e293_walk e21_to_e196_balance e35_to_e702_origin e83_to_e105_model.
From Coq Require Import Arith ZArith Lia.
From L3 Require lin3e134_tok.
Import lin3e35_hcr lin3e36_res lin3e83_law lin3e134_tok lin3e137_cnt.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition last_index m irr := (cntA m irr+(if irr then 1 else 0)-2)%nat.
Lemma last_at m irr :
 last_index m irr = (kL m - (if Nat.even m then 2 else 1))%nat.
Proof.
 pose proof (kL_ge m). unfold last_index,cntA.
 destruct (Nat.even m),irr;lia.
Qed.
Lemma last_exp m irr : 8<=expZ (last_index m irr) 2.
Proof. rewrite last_at. unfold expZ. pose proof (kL_ge m). destruct (Nat.even m);lia. Qed.
Lemma last_margin m irr :
 let ka:=(m+3)%nat in
 pK ka=expZ (last_index m irr) 2+2*Z.of_nat ka+(if Nat.even m then 19 else 17).
Proof.
 intros ka. pose proof (PZ ka ltac:(unfold ka;lia)).
 pose proof (lK_Z ka ltac:(unfold ka;lia)) as U.
 replace (4^Z.of_nat ka) with (4^Z.of_nat (m+2)*4) in U.
 2:{ unfold ka. replace (m+3)%nat with (S (m+2)) by lia.
     rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. }
 pose proof (kL_closed m). pose proof (kL_ge m).
 unfold pK,expZ. rewrite last_at. destruct (Nat.even m);unfold ka in *;lia.
Qed.
Lemma final_scale m irr :
 let ka:=(m+3)%nat in let i:=last_index m irr in
 2^pK ka=2^expZ i 2*(uK ka*(if Nat.even m then 524288 else 131072)).
Proof.
 intros ka i. pose proof (last_exp m irr) as H. fold i in H.
 pose proof (last_margin m irr) as E. cbv zeta in E. fold ka i in E.
 rewrite E,!Z.pow_add_r by (destruct (Nat.even m);lia).
 rewrite Z.pow_mul_r by lia. change ((2^2)^Z.of_nat ka) with (uK ka).
 rewrite <-Z.mul_assoc. destruct (Nat.even m);reflexivity.
Qed.

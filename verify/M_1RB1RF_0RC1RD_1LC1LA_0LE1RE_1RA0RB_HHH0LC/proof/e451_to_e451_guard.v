(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith ZArith Lia.
From L3 Require Import e26_to_e485_digits e74_to_e196_spill e83_to_e89_tokj e92_to_e509_factor.
From L3 Require lin3e134_tok.
Unset Lia Cache. Unset Nia Cache.

Module lin3e477_index.
Import lin3e35_hcr lin3e36_res lin3e83_law lin3e134_tok lin3e137_cnt.
Local Open Scope Z_scope.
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
End lin3e477_index.

Module lin3e451_guard.
Import lin3e83_law lin3e92_crossz lin3e134_tok.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma no_first ka i :
 (3<=ka)%nat -> 0<=expZ i 2 ->
 4*2^pK ka<=15*Yq ka i 2 ->
 forall j, (2<=j)%nat -> 0<=expZ i j ->
 tokJ ka i j<=14 /\ ~capK ka<=tokJ ka i j.
Proof.
 intros K E H j J. assert (P:0<2^pK ka) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 induction J as [|j J IH];intro X.
 - rewrite (full_Y ka K i 2 (le_n _) E),(cross_Y ka K i 2 (le_n _) E). lia.
 - pose proof (Yq_j1 ka K i j J X) as D.
   pose proof (IH ltac:(unfold expZ in *;lia)) as [B _].
   rewrite (full_Y ka K i j J ltac:(unfold expZ in *;lia)) in B.
   rewrite (full_Y ka K i (S j) ltac:(lia) X),(cross_Y ka K i (S j) ltac:(lia) X). lia.
Qed.
End lin3e451_guard.

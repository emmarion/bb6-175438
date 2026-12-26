From Coq Require Import Arith Lia ZArith.
From L3 Require Import lin3e35_kap lin3e83_law lin3e89_climb lin3e89_tokj lin3e92_crossz lin3e92_inv lin3e134_tok lin3e701_range lin3e703_arith.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fifthBand ka i j :=
 let X:=4^Z.of_nat (PK ka) in 16*X<4*remT ka i j /\ deficit ka i j<=20*X.
Theorem fifth_Y ka i j : (3<=ka)%nat -> (2<=j)%nat -> expOK i j ->
 8*Yq ka i j<2^pK ka<=10*Yq ka i j -> fifthBand ka i j.
Proof.
 intros K J E H. destruct (Yq_form ka i j J E) as (z & Z0 & U).
 pose proof (tok_div3 ka K i j J E) as R.
 rewrite (KR_val ka K), (tokJ_TA ka i j z ltac:(lia) Z0) in R.
 rewrite Z0 in H. pose proof (token_fifth _ _ _ (proj1 (A_big ka K)) (u_le ka K) U ltac:(lia)) as B.
 unfold fifthBand,deficit. cbv zeta. unfold KRv in R. rewrite p2_pow in R.
 assert (P:Z.of_nat (PK ka)=2*pK ka+2) by (unfold PK,pK;lia).
 pose proof (proj2 (A_big ka K)) as W. rewrite P. set (a:=2^pK ka) in *.
 replace (2^(4*pK ka+9)) with (512*(a*a*a*a)) in R.
 2:{ unfold a. replace (4*pK ka+9) with (pK ka+pK ka+pK ka+pK ka+9) by lia.
     rewrite !Z.pow_add_r by (unfold pK;lia). change (2^9) with 512. ring. }
 replace (4^(2*pK ka+2)) with (16*(a*a*a*a)).
 2:{ unfold a. change 4 with (2^2). rewrite <-Z.pow_mul_r by (unfold pK;lia).
     replace (2*(2*pK ka+2)) with (pK ka+pK ka+pK ka+pK ka+4) by lia.
     rewrite !Z.pow_add_r by (unfold pK;lia). change (2^4) with 16. ring. }
 lia.
Qed.

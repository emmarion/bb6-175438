From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e83_law lin3e35_kap lin3e92_crossz lin3e92_inv lin3e449_law lin3e89_climb lin3e89_tokj lin3e134_tok.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section Wider.
Variables A u z : Z.
Hypothesis HA : 1024 <= A.
Hypothesis Hu : 0 <= u <= A.
Hypothesis Hz : 0 <= z.
Notation Y := (5 * z + 2).
Lemma ar_wide : 28 * Y + 1 <= A -> 440 * (A * A * A * A) + 6 <= TA A u z.
Proof.
 intro H. unfold TA.
 assert (C:1048576*A<=A*A*A) by (apply ar_c;assumption).
 assert (H3 : 16 * (A * A * A * (4 * A - 15 * Y)) >= A * A * A * (55 * A + 9))
  by (rewrite Z.mul_assoc, (Z.mul_comm 16), <- Z.mul_assoc; apply Z.le_ge, Z.mul_le_mono_nonneg_l; nia).
 assert (H4:28*(A*A*Y)<=A*A*A).
 { assert (X:A*A*(28*Y)<=A*A*A) by (apply Z.mul_le_mono_nonneg_l;nia). lia. }
 assert (H5:0<=A*Y) by (apply Z.mul_nonneg_nonneg;lia).
 replace (A * A * A * (55 * A + 9)) with (55 * (A * A * A * A) + 9 * (A * A * A)) in H3 by ring.
 set (c4 := A * A * A * A) in *. set (c3 := A * A * A) in *. set (q := A * A * Y) in *. set (w := A * Y) in *.
 set (e := c3 * (4 * A - 15 * Y)) in *. lia.
Qed.
End Wider.
Lemma wide_Y ka i j : (3<=ka)%nat -> (2<=j)%nat -> expOK i j ->
 28*Yq ka i j<2^pK ka -> wide_band ka i j.
Proof.
 intros K J E H. destruct (Yq_form ka i j J E) as (z & Z0 & U).
 pose proof (tok_div3 ka K i j J E) as R.
 rewrite (KR_val ka K), (tokJ_TA ka i j z ltac:(lia) Z0) in R.
 rewrite Z0 in H. pose proof (ar_wide _ _ _ (proj1 (A_big ka K)) (u_le ka K) U ltac:(lia)) as B.
 unfold wide_band. unfold KRv in R. rewrite p2_pow in R.
 assert (P:Z.of_nat (PK ka)=2*pK ka+2) by (unfold PK,pK;lia).
 rewrite P. set (a:=2^pK ka) in *.
 replace (2^(4*pK ka+9)) with (512*(a*a*a*a)) in R.
 2:{ unfold a. replace (4*pK ka+9) with (pK ka+pK ka+pK ka+pK ka+9) by lia.
     rewrite !Z.pow_add_r by (unfold pK;lia). change (2^9) with 512. ring. }
 replace (4^(2*pK ka+2)) with (16*(a*a*a*a)).
 2:{ unfold a. change 4 with (2^2). rewrite <-Z.pow_mul_r by (unfold pK;lia).
     replace (2*(2*pK ka+2)) with (pK ka+pK ka+pK ka+pK ka+4) by lia.
     rewrite !Z.pow_add_r by (unfold pK;lia). change (2^4) with 16. ring. }
 lia.
Qed.

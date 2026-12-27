(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e26_to_e485_digits e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor.
Unset Lia Cache. Unset Nia Cache.

Module lin3e482_price.
Import lin3e83_law lin3e93_sweep.
Local Open Scope Z_scope.
Lemma factor2 w t : 2*Z.of_nat w<=t ->
 exists z,p2 t=p4 w*z.
Proof.
 intro H. exists (2^(t-2*Z.of_nat w)).
 rewrite p2_pow,p4_eq. change 4 with (2^2).
 rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia. f_equal. lia.
Qed.
End lin3e482_price.

Module lin3e492_rem.
Import lin3e35_kap lin3e35_hcr lin3e36_res lin3e83_law lin3e89_climb lin3e89_tokj lin3e92_crossz lin3e92_inv lin3e482_price lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma rem_digits ka i j w : (3<=ka)%nat -> (2*w<=P0K ka)%nat ->
 (2<=j)%nat -> expOK i j ->
 exists z,15*remT ka i j=107-1010*p4 ka-Yq ka i j+p4 w*z.
Proof.
 intros K W J E. assert (B:2*Z.of_nat w<=pK ka) by (unfold pK;lia).
 destruct (factor2 w (4*pK ka+9) ltac:(lia)) as [x X].
 destruct (factor2 w (pK ka+3) ltac:(lia)) as [y Y].
 destruct (factor2 w (3*pK ka+7) ltac:(lia)) as [h H].
 destruct (factor2 w (2*pK ka+5) ltac:(lia)) as [l L].
 destruct (factor2 w (pK ka+2) ltac:(lia)) as [d D].
 pose proof (tok_div3 ka K i j J E) as R.
 destruct (Yq_form ka i j J E) as (z & Z0 & _).
 rewrite (KR_val ka K),(tokJ_5 _ _ _ _ Z0) in R.
 unfold Bq,KRv in R. cbv zeta in R. rewrite X,Y,H,L,D in R.
 rewrite Z0.
 exists (5*x-5*(x+3*y-(5*z+2)*(15*h+3*l-d))).
 ring_simplify in R. ring_simplify.
 pose proof (PZ ka K). pose proof (lK_Z ka ltac:(lia)).
 unfold uK,pK in *. rewrite (p4_eq ka). lia.
Qed.
End lin3e492_rem.

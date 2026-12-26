From Coq Require Import Arith List NArith ZArith Bool Lia.
From L3 Require Import lin3e35_kap lin3e35_hcr lin3e36_res lin3e83_law lin3e89_climb lin3e89_tokj lin3e92_crossz lin3e92_inv lin3e482_price lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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

From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e39_inst lin3e41_tow lin3e555_order lin3e573_order lin3e579_speed lin3e584_row lin3e9_inv lin3e570_row lin3e573_land lin3e591_tests lin3e15_ucls lin3e503_direct lin3e591_land lin3e591_merge lin3e581_paid lin3e267_landing lin3e27_geo lin3e579_sync lin3e644_coeff lin3e641_shift lin3e783_width lin3e783_residue lin3e645_formula lin3e645_use.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition rowTerms k z r a A :=
 let d:=profile k z in
 (rowCredit k (S (rowIndex z)) d r a /\
   priorDiv (S (rowIndex z)) (capital d r) /\ (dlo d<=r)%Z) /\
 coeff z A /\ (forall h,60<=k -> roomAt k h -> residueAt k z r A h).
Local Open Scope Z_scope.
Lemma first_mod4 k z r u j :
 (60<=k)%nat -> (z<=k)%nat -> priorDiv (S (rowIndex z)) (capital (profile k z) r) -> (j<=u)%nat ->
 valueAt (profile k z) r u j mod 4=3.
Proof.
 intros K H V L. set (i:=rowIndex z). set (d:=profile k z).
 assert (B:(2*S 0<=PbK k)%nat) by (pose proof (bound5 k ltac:(lia));lia).
 rewrite <-(cT_mod4 k ltac:(lia) (S i)).
 apply (cancel_value d _ 0 _ (scale_even (S i))).
 - unfold capital,vL. rewrite Z.add_comm. exact (res_tower k 0 (S i) ltac:(lia) B).
 - rewrite mass_mark by (exact (proj1 (profile_ok _ _ K H)) || exact L).
   unfold gainAt. rewrite <-Z.mul_assoc.
   assert (U:(1<=speed (S i)*(u-j)+(2*speed (S i)-7))%nat).
   { (apply Nat.le_trans with (m:=((2*speed (S i)-7))%nat);[unfold speed;pose proof (Nat.pow_nonzero 2 (S i) ltac:(lia));lia|apply Nat.le_add_l]). }
   pose proof (prior_width (S i) _ (u-j) 0 V U) as A.
   change ((dlam d^Z.of_nat (u-j)*capital d r) mod mZ 0=0) in A.
   rewrite Z.mul_mod,A,Z.mul_0_r,Zmod_0_l by (pose proof (mZ_pos 0);lia). reflexivity.
Qed.
Local Open Scope Z_scope.
Section VariablePrice.
Variable coefAt : nat -> Z.
Hypothesis coef_ok : forall z, coeff z (coefAt z).
Local Open Scope nat_scope.
Lemma test_marker k r b z u j :
 let d:=profile k z in let v:=valueAt d r u j in
 60<=k -> z<=k -> rowTerms k z r b (coefAt z) ->
 j<=u/2 -> (dlo d<=v<=dM d)%Z -> markCert coefAt k z u j ->
 LandG (dcl d) (dP d) (Z.to_N v) /\
 (j=u/2 -> merge_test (dP d) (dD0 d) v).
Proof.
 intros d v K Z0 P J B (h & [H W] & F & M).
 assert (U:j<=u) by (pose proof (Nat.Div0.mul_div_le u 2);lia).
 pose proof (marker_residue coefAt coef_ok k r z u j h K (proj2 (proj2 P) h K (conj H W)) H W Z0 U) as E.
 pose proof (proj1 (proj2 (profile_ok k z K Z0))) as R.
 pose proof (corrected_land (dP d) (rowClass z) h (corrected coefAt k z u j) v
    R (profile_class z) B (first_mod4 k z r u j K Z0 (proj1 (proj2 (proj1 P))) U) E F) as T.
 split;[exact T|intro Q].
 exact (corrected_merge k z h (corrected coefAt k z u j) v K Z0 W B T E (M Q)).
Qed.
Lemma test_child k r b z u :
 let d:=profile k z in
 60<=k -> z<=k -> rowTerms k z r b (coefAt z) ->
 (forall h,S u<=h<=u+3 -> rowFund d r h) -> childCert coefAt k z u ->
 accepts (dP d) (hitAt d r u).
Proof.
 intros d K Z0 P F (a & h & t & [H W] & G).
 pose proof (hit_residue coefAt coef_ok k r z u h K (proj2 (proj2 P) h K (conj H W)) H W Z0
    (F (S u) ltac:(lia)) (F (S (S u)) ltac:(lia))) as E.
 pose proof (proj1 (row_hit d r u (proj2 (profile_ok k z K Z0)) (Z.lt_le_incl _ _ (proj1 (proj2 (proj2 (proj2 (proj1 (proj1 P))))))) F)) as B.
 exists a,h,t. rewrite <-E in G. fold d in G.
 assert (Q:Z.to_N (hitAt d r u mod mZ h)=(Z.to_N (hitAt d r u) mod 4^N.of_nat (S h))%N).
 { apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z.
   rewrite !Z2N.id by (try exact B;apply Z.mod_pos_bound,mZ_pos). reflexivity. }
 rewrite Q in G. exact G.
Qed.
End VariablePrice.

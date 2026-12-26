From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e39_inst lin3e41_tow lin3e555_order lin3e573_order lin3e579_speed lin3e584_row lin3e9_inv lin3e570_row lin3e573_land lin3e591_tests lin3e15_cross lin3e15_ucls lin3e28_merge lin3e503_direct lin3e580_sound lin3e591_land lin3e591_merge lin3e581_paid lin3e267_landing lin3e27_geo lin3e579_sync lin3e644_row lin3e644_width lin3e644_coeff.
Import ListNotations.
From L3 Require Import lin3e645_formula.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma row_mod4 k z r u j :
 (60<=k)%nat -> (z<=k)%nat -> deep_div (S (rowIndex z)) (capital (profile k z) r) -> (j<=u)%nat ->
 valueAt (profile k z) r u j mod 4=3.
Proof.
 intros K H V L. set (i:=rowIndex z). set (d:=profile k z).
 assert (B:(2*S 0<=PbK k)%nat) by (pose proof (bound5 k ltac:(lia));lia).
 rewrite <-(cT_mod4 k ltac:(lia) (S i)).
 apply (cancel_value d _ 0 _ (scale_even (S i))).
 - unfold capital,vL. rewrite Z.add_comm. exact (res_tower k 0 (S i) ltac:(lia) B).
 - rewrite mass_mark by (exact (proj1 (profile_ok _ _ K H)) || exact L).
   unfold gainAt. rewrite <-Z.mul_assoc.
   assert (U:(1<=speed (S i)*(u-j)+2*speed (S i))%nat).
   { (apply Nat.le_trans with (m:=(2*speed (S i))%nat);[unfold speed;pose proof (Nat.pow_nonzero 2 (S i) ltac:(lia));lia|apply Nat.le_add_l]). }
   pose proof (div_width (S i) _ (u-j) 0 V U) as A.
   change ((dlam d^Z.of_nat (u-j)*capital d r) mod mZ 0=0) in A.
   rewrite Z.mul_mod,A,Z.mul_0_r,Zmod_0_l by (pose proof (mZ_pos 0);lia). reflexivity.
Qed.
Local Open Scope Z_scope.
Section VariablePrice.
Variable coefAt : nat -> Z.
Hypothesis coef_ok : forall z, coeff z (coefAt z).
Local Open Scope nat_scope.
Definition markCert k z u j :=
 let P:=dP (profile k z) in let X:=corrected coefAt k z u j in
 exists h, roomAt k h /\ WokG X (rowClass z) P h 3=true /\
 (j=u/2 -> mwin false P h h (mergeCode X h)=true).
Definition childCert k z u :=
 let P:=dP (profile k z) in
 exists a h t, roomAt k h /\
 allGate (2*S P+2) a h t (Z.to_N (correctedHit coefAt k z u mod mZ h))=true.
Lemma one_mark k r b z u j :
 let d:=profile k z in let v:=valueAt d r u j in
 60<=k -> z<=k -> rowFacts k z r b (coefAt z) ->
 j<=u/2 -> (dlo d<=v<=dM d)%Z -> markCert k z u j ->
 LandG (dcl d) (dP d) (Z.to_N v) /\
 (j=u/2 -> merge_test (dP d) (dD0 d) v).
Proof.
 intros d v K Z0 P J B (h & [H W] & F & M).
 assert (U:j<=u) by (pose proof (Nat.Div0.mul_div_le u 2);lia).
 pose proof (plain_marker coefAt coef_ok k r b z u j h K P H W Z0 U) as E.
 pose proof (proj1 (proj2 (profile_ok k z K Z0))) as R.
 pose proof (corrected_land (dP d) (rowClass z) h (corrected coefAt k z u j) v
    R (profile_class z) B (row_mod4 k z r u j K Z0 (proj1 (proj2 (proj1 P))) U) E F) as T.
 split;[exact T|intro Q].
 exact (corrected_merge k z h (corrected coefAt k z u j) v K Z0 W B T E (M Q)).
Qed.
Lemma one_child k r b z u :
 let d:=profile k z in
 60<=k -> z<=k -> rowFacts k z r b (coefAt z) ->
 (forall h,S u<=h<=u+3 -> rowFund d r h) -> childCert k z u ->
 accepts (dP d) (hitAt d r u).
Proof.
 intros d K Z0 P F (a & h & t & [H W] & G).
 pose proof (plain_hit coefAt coef_ok k r b z u h K P H W Z0
    (F (S u) ltac:(lia)) (F (S (S u)) ltac:(lia))) as E.
 pose proof (proj1 (row_hit d r u (proj2 (profile_ok k z K Z0)) (Z.lt_le_incl _ _ (proj1 (proj2 (proj2 (proj2 (proj1 (proj1 P))))))) F)) as B.
 exists a,h,t. rewrite <-E in G. fold d in G.
 assert (Q:Z.to_N (hitAt d r u mod mZ h)=(Z.to_N (hitAt d r u) mod 4^N.of_nat (S h))%N).
 { apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z.
   rewrite !Z2N.id by (try exact B;apply Z.mod_pos_bound,mZ_pos). reflexivity. }
 rewrite Q in G. exact G.
Qed.
End VariablePrice.

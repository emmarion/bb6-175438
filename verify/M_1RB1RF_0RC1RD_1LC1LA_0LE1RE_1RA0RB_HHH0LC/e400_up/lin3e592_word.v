From L3 Require lin3e267_law lin3e493_match lin3e508_bound lin3e579_res lin3e584_row lin3e591_affine lin3e592_base lin3e592_bounds lin3e592_credit lin3e592_limit lin3e592_room lin3e592_size lin3e93_sweep lin3e9_inv lin3s7_blk.
From Coq Require Import ZArith Arith Lia List.
From L3 Require Import lin3e584_row lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT p4.
From L3 Require Import lin3e592_size lin3e592_base lin3e592_limit lin3e592_room lin3e508_bound lin3s7_blk lin3e591_affine lin3e592_bounds lin3e592_credit lin3e267_law lin3e9_inv lin3e493_match lin3e579_res lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Definition adjusts z u f :=
 (p4 (lock z u)|f) /\ -16*p4 (envelope z u)<=f<=16*p4 (envelope z u).
Lemma low_copy y z u k a d f :
 let c:=seedValue (rowIndex z) a d in
 (lock z u<=k)%nat -> adjusts z u f ->
 residue15 y k (c+87*f) -> residue15 y (lock z u) c.
Proof.
 intros c H [[q Q] _] E.
 apply (shrink15 _ _ _ _ (87*q) H).
 replace (p4 (lock z u)*(87*q)) with (87*f) by (rewrite Q;ring). exact E.
Qed.
Lemma low_target y z u k a d :
 let i:=rowIndex z in let b:=seedWidth i in
 (lock z u<=k)%nat -> residue15 y (lock z u) (seedValue i a d) ->
 exists q,Z.of_N y=a*target k i+d+q*mZ b.
Proof.
 intros i b H C. pose proof (base_room z u) as U. fold i in U.
 assert (D:(S b<=lock z u)%nat) by (unfold b,seedWidth;lia).
 destruct (keep15 y _ _ _ D C) as [w W].
 destruct (quad_div (S b) k ltac:(lia)) as [v V].
 pose proof (target_affine k i ltac:(lia)) as R.
 rewrite V in R. unfold seedValue in W.
 rewrite p4_eq in W,R. fold (mZ b) in W,R.
 apply (residue_diff _ _ _ (mZ_pos b)).
 apply (cancel15 b _ _ (a*v*basePart i-w)). nia.
Qed.
Theorem credit_full y z u k a d f :
 let i:=rowIndex z in let b:=seedWidth i in
 (lock z u<=k)%nat -> smallShift a d -> adjusts z u f ->
 residue15 y k (seedValue i a d+87*f) ->
 (forall q,Z.of_N y=a*target k i+d+q*mZ b -> okW (lowW y b)) ->
 okW (lowW y (testWidth k z u)).
Proof.
 intros i b H A F R W.
 pose proof (low_copy y z u k a d f H F R) as L.
 destruct (low_target y z u k a d H L) as [q Q].
 destruct (test_room k z u H) as [_ [D B]].
 destruct (seed_small i a d A) as [X Y].
 destruct (shifted_small z u a d f A (proj2 F)) as [U V].
 pose proof (base_room z u) as T. fold i in T.
 pose proof (seed_unit i a d 0 A) as G. rewrite Z.mul_0_r,Z.add_0_r in G.
 exact (seeded_credit y b (lock z u) k (extraWidth z u) (seedValue i a d) (seedValue i a d+87*f) ltac:(unfold b,seedWidth;lia) H D B
    (W q Q) L G X Y (seed_unit i a d f A) U V R).
Qed.

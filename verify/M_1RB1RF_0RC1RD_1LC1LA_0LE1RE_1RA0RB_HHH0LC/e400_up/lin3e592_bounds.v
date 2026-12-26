From L3 Require lin3e508_dist lin3e584_row lin3e591_affine lin3e592_limit lin3e592_size lin3e93_sweep.
From Coq Require Import ZArith Arith Lia List.
From L3 Require Import lin3e508_dist lin3e584_row lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT p4.
From L3 Require Import lin3e592_size lin3e592_limit lin3e591_affine lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Definition seedWidth i := (2*i+16)%nat.
Definition smallShift a d := -16<=a<=16 /\ -100<=d<=100 /\ ~ (3|a).
Definition seedValue i a d := a*constantPart i+15*d.
Lemma origin_bounds i :
 1<=constantPart i<=40000*p4 (2*i) /\ 1<=basePart i<=40000*p4 (2*i).
Proof.
 induction i as [|i [H G]];[vm_compute;repeat split;discriminate|].
 replace (2*S i)%nat with (S (S (2*i))) by lia. rewrite !quad_step.
 cbn [constantPart]. unfold basePart in *. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 pose proof (quad_pos (2*i)). split;lia.
Qed.
Lemma seed_bounds i a d : smallShift a d ->
 -1000000*p4 (2*i)<=seedValue i a d<=1000000*p4 (2*i).
Proof.
 intros [A [D _]]. unfold seedValue. pose proof (proj1 (origin_bounds i)).
 pose proof (quad_pos (2*i)). nia.
Qed.
Lemma seed_unit i a d f : smallShift a d ->
 ~ (15|seedValue i a d+87*f).
Proof.
 intros [_ [_ G]] [q E]. apply G. destruct (constant_unit i) as [v V].
 exists (5*q-5*d-29*f-a*v). unfold seedValue in E. rewrite V in E. nia.
Qed.
Lemma seed_small i a d : smallShift a d ->
 -p4 (seedWidth i)<=seedValue i a d /\ 2*seedValue i a d<=p4 (seedWidth i).
Proof.
 intro H. pose proof (seed_bounds i _ _ H). pose proof (quad_pos (2*i)).
 unfold seedWidth. rewrite quad_plus. change (p4 16) with 4294967296. lia.
Qed.
Lemma shifted_small z u a d f :
 let i:=rowIndex z in let c:=seedValue i a d+87*f in
 smallShift a d -> -16*p4 (envelope z u)<=f<=16*p4 (envelope z u) ->
 -p4 (extraWidth z u)<=c /\ 2*c<=p4 (extraWidth z u).
Proof.
 intros i c A F. pose proof (seed_bounds i a d A).
 pose proof (quad_le (2*i) (envelope z u+2*i) ltac:(lia)).
 pose proof (quad_le (envelope z u) (envelope z u+2*i) ltac:(lia)).
 pose proof (quad_pos (envelope z u)).
 unfold extraWidth,c. fold i. rewrite quad_plus. change (p4 24) with 281474976710656. lia.
Qed.

From L3 Require lin3e35_hcr lin3e35_kap lin3e40_w3 lin3e508_dist lin3e510_spans lin3e591_tests lin3e592_base lin3e592_limit lin3e93_sweep.
From Coq Require Import ZArith Arith Lia List.
From L3 Require Import lin3e508_dist lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT p4.
From L3 Require Import lin3e592_base lin3e591_tests lin3e40_w3 lin3e35_kap lin3e35_hcr lin3e592_limit lin3e510_spans lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma quad_square t : (12<=t)%nat -> 1920*(Z.of_nat t*Z.of_nat t)<=p4 t.
Proof.
 intro H. induction H as [|t H IH].
 - change (p4 12) with 16777216. lia.
 - rewrite quad_step,Nat2Z.inj_succ. nia.
Qed.
Lemma reserve_width z u :
 240*Z.of_nat (extraWidth z u)<=p4 (lock z u).
Proof.
 pose proof (base_room z u).
 pose proof (proj2 (extra_bounds z u)).
 pose proof (quad_square (lock z u) ltac:(lia)).
 rewrite <-Nat2Z.inj_mul in H1. lia.
Qed.
Lemma room_budget k h :
 (3<=k)%nat -> 120*Z.of_nat (S h)<=p4 k -> roomAt k h.
Proof.
 intros K B. rewrite p4_eq in B. unfold roomAt,P0K.
 pose proof (P3_u k K). pose proof (lK_Z k ltac:(lia)). split;lia.
Qed.
Theorem test_room k z u :
 (lock z u<=k)%nat ->
 roomAt k (testWidth k z u) /\
 (lock z u<=extraWidth z u)%nat /\
 240*Z.of_nat (extraWidth z u)<=p4 (lock z u).
Proof.
 intro H. pose proof (base_room z u). pose proof (reserve_width z u) as R.
 split;[|exact (conj (proj1 (extra_bounds z u)) R)].
 apply room_budget;[lia|].
 pose proof (quad_le _ _ H). pose proof (scale_bound k ltac:(lia)).
 unfold testWidth. lia.
Qed.

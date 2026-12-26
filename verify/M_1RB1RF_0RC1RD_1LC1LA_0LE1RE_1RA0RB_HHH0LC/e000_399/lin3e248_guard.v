From L3 Require lin3z07_g1r.
From L3 Require Import lin3e213_train lin3e216_room lin3e233_train lin3e241_size lin3e245_fire.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e247_train lin3e247_paid lin3e246_five lin3e202_five lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cap_power z b g u :
 (b<=2*N.of_nat z)%N -> (g<=N.shiftl 1 b)%N -> u<=N.to_nat g ->
 (Z.of_nat u<=p4 z)%Z.
Proof.
 intros B G U. unfold p4. rewrite Z.shiftl_mul_pow2,Z.mul_1_l by lia.
 rewrite N.shiftl_mul_pow2,N.mul_1_l in G.
 apply N2Z.inj_le in G. rewrite N2Z.inj_pow in G.
 eapply Z.le_trans with (m:=(2^Z.of_N b)%Z);[lia|apply Z.pow_le_mono_r;lia].
Qed.
Lemma fifth_size :
 N.of_nat (size5 (fourthSize 5) (span4 1))=1966261%N.
Proof.
 pose proof child_size5. pose proof (proj2 (proj2 size961)).
 unfold size5,span4,z3. lia.
Qed.
Lemma fifth_space g : (16*p4 (odd4 1)<=Z.of_nat g)%Z -> g<=N.to_nat rear ->
 (2*p4 (span4 1)<=Z.of_nat g<=p4 (z3 (fourthSize 5) (span4 1)))%Z.
Proof.
 intros L U. split.
 - pose proof (compare_p4 (span4 1) (odd4 1) (Nat.le_sub_l _ _)).
   pose proof (four_pos (odd4 1)). clear - L H H0. lia.
 - exact (cap_power (z3 (fourthSize 5) (span4 1)) 2100000%N rear g ltac:(pose proof fifth_size as E;unfold size5 in E;clear - E;lia)
     (proj1 (N.leb_le _ _) lin3z07_g1r.initial_ceiling) U).
Qed.

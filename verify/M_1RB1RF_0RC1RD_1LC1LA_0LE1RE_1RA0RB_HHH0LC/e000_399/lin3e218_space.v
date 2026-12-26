From L3 Require lin3z07_g1r.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e136_gap lin3e213_train lin3e203_ret lin3e203_parent lin3e201_apply lin3e201_law lin3e202_five lin3e216_five lin3e216_room lin3e217_five lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ample z g := (1024*p4 z<=Z.of_nat g)%Z.
Definition slack z h := (256*p4 z<=Z.of_nat h)%Z.
Lemma slack_bound t z V g :
 20<=t -> sizeV t<=z -> ample z g ->
 (V<=p4 (S (sizeV t)))%Z ->
 slack z (remains (sizeV t) V (g-needed t)).
Proof.
 intros P Z0 G B.
 pose proof (frozen_bound _ P) as F.
 pose proof (compare_p4 (front t) z ltac:(unfold front,sizeV in *;lia)).
 pose proof (compare_p4 (sizeV t) z Z0).
 pose proof (p4_Lp (sizeV t-1)) as L.
 replace (S (sizeV t-1)) with (sizeV t) in L by (unfold sizeV;lia).
 pose proof (four_pos z).
 unfold ample in G. unfold frozenLen in F. rewrite fourS in B.
 unfold slack,remains,gdead. rewrite fourS. lia.
Qed.
Lemma binary_room z b g :
 (2*N.of_nat z+10<=b)%N -> (N.shiftl 1 b<=g)%N ->
 ample z (N.to_nat g).
Proof.
 intros Z0 H. unfold ample,p4.
 rewrite Z.shiftl_mul_pow2,Z.mul_1_l by lia.
 replace 1024%Z with (2^10)%Z by reflexivity.
 rewrite <-Z.pow_add_r by lia.
 rewrite N.shiftl_mul_pow2,N.mul_1_l in H.
 apply N2Z.inj_le in H. rewrite N2Z.inj_pow in H.
 eapply Z.le_trans;[|replace (Z.of_nat (N.to_nat g)) with (Z.of_N g) by lia;exact H].
 apply Z.pow_le_mono_r;lia.
Qed.
Lemma level_room : ample (sizeV (t0 1)+S (height 5)) (N.to_nat rear).
Proof.
 rewrite both_size.
 eapply binary_room;[|exact (proj1 (N.leb_le _ _) lin3z07_g1r.long_rear)].
 apply N.leb_le. vm_compute. reflexivity.
Qed.

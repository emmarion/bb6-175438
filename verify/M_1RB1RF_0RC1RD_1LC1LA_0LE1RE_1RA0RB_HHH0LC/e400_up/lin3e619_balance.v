From L3 Require lin3e19_cert lin3e227_upper lin3e230_cost lin3e261_birth lin3e27_law lin3e34_tr lin3e41_cyc lin3e41_tow lin3e537_cross.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e230_cost lin3e41_tow lin3e537_cross lin3e261_birth lin3e19_cert lin3e27_law lin3e34_tr lin3e41_cyc lin3e227_upper.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 debc U16' tollL.
Local Open Scope Z_scope.
Definition savedWord P x u := gBS P x [] (Z.to_N (u-tollL P)).
Definition mergeFee P x :=
 tollL P+4+MRof P x+Z.of_nat (debc (2*P+3))+U16' P.
Lemma mr_mono P x y : x<=y -> MRof P x<=MRof P y.
Proof.
 intro H. assert (A:0<=128*4^Z.of_nat P) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ A H). unfold MRof. lia.
Qed.
Lemma exact_word P x u :
 0<=u-tollL P -> MRof P x+4<=u-tollL P ->
 Z.of_N (savedWord P x u)=u-tollL P-4-MRof P x.
Proof.
 intros B H. unfold savedWord,gBS. rewrite (Z2N.id _ B).
 change (last (newL P x []) 0) with x. unfold MRof in *.
 rewrite Z2N.id by lia. lia.
Qed.
Theorem merge_balance d x u :
 seedRoom d u -> loneAdmission d x ->
 thirdGap (dP d) (savedWord (dP d) x u)=u-mergeFee (dP d) x.
Proof.
 intros [_ B] A. pose proof (mr_mono (dP d) x (dM d) (proj2 (proj1 (lone_range d x A)))).
 unfold thirdGap,mergeFee. rewrite exact_word by lia. lia.
Qed.

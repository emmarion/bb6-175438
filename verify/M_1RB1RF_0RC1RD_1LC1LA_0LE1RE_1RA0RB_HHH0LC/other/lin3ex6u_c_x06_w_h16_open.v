From L3 Require lin3e20_zone lin3e223_place lin3e227_room lin3e227_start lin3e35_kap lin3e38_fin lin3e42_fast lin3e506_start lin3e93_sweep lin3ex6u_c_x06_w_h15_line lin3h15_e504_class lin3h15_e505_step lin3h15_e525_depth lin3h16_open lin3x03_pay.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3e42_fast lin3e227_start lin3e223_place lin3e506_start lin3e20_zone lin3e35_kap lin3e227_room lin3e38_fin lin3e93_sweep lin3h15_e504_class lin3h15_e505_step lin3h15_e525_depth.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h16_open.
Local Notation matureLine := lin3x03_pay.anyLevel.
Lemma open_funds ka y :
 6<=ka<=ka -> (2048*(p4 (upperP ka)*p4 (upperP ka))<=Z.of_N (N.of_nat (y-2)))%Z ->
 @fundsAt true ka 0 (initialFields y).
Proof.
 intros K Y. unfold fundsAt,frame,initialFields,writes. cbn [map seq].
 apply large_B0;[exact (regA_PL ka 1 ltac:(lia))| |exact Y].
 pose proof (Z.div_mod (4^Z.of_nat (Pnx (PK ka))-
       (12*Z.of_nat (Pnx (PK ka))+16)) 4 ltac:(lia)).
 pose proof (Z.mod_pos_bound (4^Z.of_nat (Pnx (PK ka))-
       (12*Z.of_nat (Pnx (PK ka))+16)) 4 ltac:(lia)).
 change (4*M2K ka<=4^Z.of_nat (upperP ka))%Z. unfold M2K,upperP. lia.
Qed.
Theorem open_rises ka y :
 8<=ka<=ka -> (2048*(p4 (upperP ka)*p4 (upperP ka))<=Z.of_N (N.of_nat (y-2)))%Z ->
 @bills true ka 0 3 (zStart ka y) (@line true ka 3 (openRow ka y) []) /\
 @fundsAt true ka 3 (openRow ka y).
Proof.
 intros K Y.
 destruct (lin3ex6u_c_x06_w_h15_line.origin_bills ka 0 3 (initialFields y) [] (openRow ka y) [] ltac:(lia) ltac:(lia)
   (conj eq_refl eq_refl) (open_funds ka y ltac:(lia) Y) (open_calls ka y)) as (B & _ & F).
 split;[exact B|exact F].
Qed.

From L3 Require lin3e224_cross lin3e35_kap lin3e481_width lin3e507_bill lin3e507_bit lin3e508_dist lin3e510_size lin3e511_scale lin3e512_cert lin3e512_guard lin3e512_hit lin3e557_early.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e508_dist lin3e510_size lin3e511_scale.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e481_width.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e507_bit lin3e507_bill.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e512_hit lin3e224_cross.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e512_cert.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e512_cert lin3e512_guard lin3e557_early.
Local Open Scope Z_scope.
Theorem low_accepts ka d : (spanT d<=ka+6)%nat ->
 let h:=witness ka d in (2*S h<=P0K ka)%nat /\ accepts ka d h h 3=true.
Proof.
 intros K h. destruct (space_low ka d K) as [T J]. fold (witness ka d) h in J.
 destruct (amount_low ka d K) as (y & E & L & U).
 assert (H:(4<=h)%nat) by (unfold h,witness,height,widthR;lia).
 assert (I:(S h=ka+height d)%nat) by (unfold h,witness,height,widthR;lia).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z,I. exact U. }
 destruct (words_low ka d y ltac:(unfold lowWidth,spanT in *;lia) E M) as (R & D & A & B & C).
 unfold spanT in K.
 assert (V:(2*S h<=P0K ka)%nat) by lia.
 split;[exact V|]. unfold accepts. rewrite (carry_residue ka d (S h) (Z.of_N y) ltac:(lia) V E),I.
 rewrite Z.mod_small by lia. rewrite N2Z.id.
 replace (Z.to_N (2*sizeZ ka+4)) with (N.of_nat (qHigh ka)) by
   (rewrite <-size_value by lia;unfold qHigh;lia).
 apply higher_prices;try assumption;try (clear - H J L;lia).
 apply N2Z.inj_le. rewrite radix_Z,N2Z.inj_add,!N2Z.inj_mul,nat_N_Z.
 rewrite <-I,quad_step in U. change (Z.of_N 8) with 8. change (Z.of_N 7) with 7. lia.
Qed.

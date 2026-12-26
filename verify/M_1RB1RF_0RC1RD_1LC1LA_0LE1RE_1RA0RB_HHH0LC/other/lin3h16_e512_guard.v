From L3 Require lin3e224_cross lin3e255_tick lin3e257_gate lin3e35_kap lin3e481_width lin3e507_bit lin3e508_dist lin3e510_size lin3e512_cert lin3h15_base lin3h16_base lin3h16_e507_bill lin3h16_e507_guard lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_hit lin3h16_e512_size lin3h16_e512_words.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e508_dist lin3e510_size.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e481_width.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e507_bit.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e224_cross.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e512_cert lin3e255_tick lin3e257_gate.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3h15_base lin3h16_base lin3h16_e507_bill lin3h16_e507_seq lin3h16_e507_guard lin3h16_e511_scale lin3h16_e512_hit lin3h16_e512_size lin3h16_e512_words.
Section Line.
Context {LINE_ : Line}.
Local Notation fee_land := (@lin3h16_e507_guard.fee_land LINE_).
Local Notation carry_residue := (@lin3h16_e512_hit.carry_residue LINE_).
Local Notation carry_amount := (@lin3h16_e512_size.carry_amount LINE_).
Local Notation height_space := (@lin3h16_e512_size.height_space LINE_).
Local Notation carry_words := (@lin3h16_e512_words.carry_words LINE_).
Definition witness ka d := (ka+height d-1)%nat.
Theorem carry_accepts ka d : spanW ka d ->
 let h:=witness ka d in (2*S h<=P0K ka)%nat /\ accepts ka d h h 3=true.
Proof.
 intros K h. destruct (height_space ka d K) as [T J]. fold (witness ka d) h in J.
 destruct (carry_amount ka d K) as (y & E & L & U).
 assert (H:(4<=h)%nat) by (unfold h,witness,height,widthR;lia).
 assert (I:(S h=ka+height d)%nat) by (unfold h,witness,height,widthR;lia).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z,I. exact U. }
 destruct (carry_words ka d y K E M) as (R & D & A & B & C).
 unfold spanW,spanT in K.
 assert (V:(2*S h<=P0K ka)%nat) by lia.
 split;[exact V|]. unfold accepts. rewrite (carry_residue ka d (S h) (Z.of_N y) ltac:(lia) V E),I.
 rewrite Z.mod_small by lia. rewrite N2Z.id.
 replace (Z.to_N (2*sizeZ ka+4)) with (N.of_nat (qHigh ka)) by
   (rewrite <-size_value by lia;unfold qHigh;lia).
 apply higher_prices;try assumption;try (clear - H J L;lia).
 apply N2Z.inj_le. rewrite radix_Z,N2Z.inj_add,!N2Z.inj_mul,nat_N_Z.
 rewrite <-I,quad_step in U. change (Z.of_N 8) with 8. change (Z.of_N 7) with 7. lia.
Qed.
Definition fullRange ka d u :=
 0<=realHit ka d u /\ 2*realHit ka d u<=5*4^Z.of_nat (qHigh ka).
Theorem carry_lands ka d u : spanW ka d ->
 let h:=witness ka d in
 (lands (root ka h h 3) u (fee ka d) <-> fullRange ka d u).
Proof.
 intro K. destruct (carry_accepts ka d K) as [V A]. unfold spanW,spanT in K.
 intro h. unfold fullRange. rewrite fee_land by assumption || lia. fold h in A. tauto.
Qed.
End Line.

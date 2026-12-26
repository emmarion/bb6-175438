From L3 Require lin3e134_tok lin3e787_stop lin3v04_band.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e223_place lin3e92_inv.
Import ListNotations.
From L3 Require Import lin3e710_exact lin3e83_law lin3e308_gate lin3e308_test lin3e308_factor lin3e525_relay lin3e699_bound lin3e699_space lin3e224_class lin3e699_guard lin3e699_pin lin3i45_band lin3x07_fcap lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition liftFour k q := let x:=1021*256*1021*measured k q in 9*x<2^pK k<=160*x.
Lemma lift_wide k q : wideFour k q -> liftFour k q.
Proof. unfold wideFour,liftFour. cbv zeta. pose proof (Z.pow_nonneg 2 (pK k) ltac:(lia)). lia. Qed.
Lemma lift_multiplier k q : liftFour k q -> fourthBand k q.
Proof. unfold liftFour,fourthBand. cbv zeta. lia. Qed.
Lemma lift_date k q : (7<=k)%nat -> liftFour k q -> lastTurn k=q.
Proof. intros K H. exact (fourth_date k q K (lift_multiplier _ _ H)). Qed.
Lemma lift_stop k q : liftFour k q -> lin3e787_stop.chooseStop k q=lin3e787_stop.MergeFour.
Proof.
 unfold liftFour,lin3e787_stop.chooseStop. cbv zeta. intros [A B].
 assert (0<measured k q) by lia.
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end.
 reflexivity.
Qed.
Lemma lift_arith a Y D : (1024<=a -> 0<=Y -> 9*Y<=a -> 3*D<=7680*(a*a*a*Y)+384*(a*a*Y) -> D<=20*(16*(a*a*a*a)))%Z.
Proof.
 intros A Y0 H E.
 assert (P2:(0<=a*a)%Z) by (apply Z.mul_nonneg_nonneg;lia). assert (P3:(0<=a*a*a)%Z) by (apply Z.mul_nonneg_nonneg;lia).
 assert (H1:(a*a*a*(9*Y)<=a*a*a*a)%Z) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (H2:(a*a*(9*Y)<=a*a*a)%Z) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (H3:(a*a*a*1024<=a*a*a*a)%Z) by (apply Z.mul_le_mono_nonneg_l;assumption).
 replace (a*a*a*(9*Y))%Z with (9*(a*a*a*Y))%Z in H1 by ring. replace (a*a*(9*Y))%Z with (9*(a*a*Y))%Z in H2 by ring.
 revert E H1 H2 H3 P3. generalize (a*a*a*Y)%Z,(a*a*Y)%Z,(a*a*a*a)%Z,(a*a*a)%Z. clear. intros. lia.
Qed.
Theorem chooses_lift k q : (7<=k)%nat -> liftFour k q -> mergeLift k (20+8*(q+2)) (3+2*(q+2)).
Proof.
 intros K H. pose proof (fourth_date k q K (lift_multiplier _ _ H)) as E.
 pose proof (proj1 (turn_spec k K)). pose proof (mature_room k K).
 set (i:=(20+8*(q+2))%nat). set (t:=(3+2*(q+2))%nat).
 assert (A:largeExp k i t) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A (i+6)%nat (S (S t)) ltac:(clear;lia)) as V.
 split;[exact (fourth_break k q K (lift_multiplier _ _ H))|]. split;[exact V|].
 destruct (four_amounts k i t ltac:(clear -K;lia) A) as (_ & _ & D & _).
 assert (U:amount k i t=measured k q) by apply meter_formula. rewrite U in D.
 pose proof (lin3e92_inv.valOKh_exp k ltac:(clear - K;lia) _ _ V) as Ex.
 assert (P0:(0<2^pK k)%Z) by (apply Z.pow_pos_nonneg;unfold pK;clear;lia).
 destruct (lin3v04_band.deficit_Y k (i+6) (2+S (S t)) ltac:(clear - K;lia) ltac:(clear;lia) Ex) as (z & Z0 & Uz & H3 & ->).
 unfold amount in D. rewrite Z0 in D.
 pose proof (proj1 (lin3e134_tok.A_big k ltac:(clear - K;lia))) as Ab.
 pose proof (lin3e134_tok.u_le k ltac:(clear - K;lia)) as Ul.
 apply (lift_arith (2^pK k) (5*z+2)).
 - clear - Ab. lia.
 - clear - Uz. lia.
 - rewrite D. unfold liftFour in H. cbv zeta in H. clear - H. lia.
 - rewrite H3. pose proof (Z.mul_nonneg_nonneg (2^pK k) (5*z+2) ltac:(clear - P0;lia) ltac:(clear - Uz;lia)) as Q1.
   clear - Q1 Ul Uz P0. lia.
Qed.
Theorem liftcap k q :
 (3<=k)%nat -> mergeLift k (20+8*(q+2)) (3+2*(q+2)) ->
 Z.of_N (externalGap k q)<=64*p4 (upperP k).
Proof.
 intros K H.
 pose proof (lift_ceiling k _ _ K H) as X. cbv zeta in X.
 replace (20+8*(q+2))%nat with (20+8*S q+8)%nat in X by lia.
 replace (3+2*(q+2))%nat with (S (S (3+2*S q))) in X by lia.
 unfold externalGap. fold (tokenPrice k q) in X.
 set (T:=tokenPrice k q) in *.
 assert (P:0<=p4 (upperP k)) by (rewrite p4_eq;apply Z.pow_nonneg;lia).
 assert (Dv:T/15<=64*p4 (upperP k)-4) by (apply Z.div_le_upper_bound;lia).
 assert (Mx:Z.of_N (Z.to_N (4+T/15))<=Z.max 0 (4+T/15)) by (destruct (4+T/15);cbn;lia).
 lia.
Qed.

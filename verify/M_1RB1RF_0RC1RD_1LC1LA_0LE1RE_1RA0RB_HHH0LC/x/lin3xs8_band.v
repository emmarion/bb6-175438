From L3 Require lin3e134_tok lin3e787_stop lin3v04_band.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e223_place lin3e92_inv.
Import ListNotations.
From L3 Require Import lin3e710_exact lin3e83_law lin3e308_gate lin3e308_test lin3e308_factor lin3e525_relay lin3e699_bound lin3e699_space lin3e224_class lin3e699_guard lin3e699_pin lin3i45_band lin3x07_fcap lin3e93_sweep lin3xs8_full lin3xs8_cap.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xs8: the MergeFour stop down to crossing ratio 75/11 (and up to 160).  Not a statement that the machine never halts. *)
Definition fullFour k q := let x:=1021*256*1021*measured k q in 75*x<11*2^pK k /\ 2^pK k<=160*x.
Lemma full_multiplier k q : fullFour k q -> fourthBand k q.
Proof. unfold fullFour,fourthBand. cbv zeta. lia. Qed.
Lemma full_date k q : (7<=k)%nat -> fullFour k q -> lastTurn k=q.
Proof. intros K H. exact (fourth_date k q K (full_multiplier _ _ H)). Qed.
Lemma full_stop k q : fullFour k q -> lin3e787_stop.chooseStop k q=lin3e787_stop.MergeFour.
Proof.
 unfold fullFour,lin3e787_stop.chooseStop. cbv zeta. intros [A B].
 assert (0<measured k q) by lia.
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end.
 reflexivity.
Qed.
Lemma full_arith a Y D : (1024<=a -> 0<=Y -> 75*Y<11*a -> 3*D<=7680*(a*a*a*Y)+384*(a*a*Y) -> 15*D<=352*(16*(a*a*a*a)))%Z.
Proof.
 intros A Y0 H E.
 assert (P2:(0<=a*a)%Z) by (apply Z.mul_nonneg_nonneg;lia). assert (P3:(0<=a*a*a)%Z) by (apply Z.mul_nonneg_nonneg;lia).
 assert (H1:(a*a*a*(75*Y)<=a*a*a*(11*a-1))%Z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H2:(a*a*(75*Y)<=a*a*(11*a))%Z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H3:(a*a*a*1024<=a*a*a*a)%Z) by (apply Z.mul_le_mono_nonneg_l;assumption).
 replace (a*a*a*(75*Y))%Z with (75*(a*a*a*Y))%Z in H1 by ring. replace (a*a*(75*Y))%Z with (75*(a*a*Y))%Z in H2 by ring.
 replace (a*a*a*(11*a-1))%Z with (11*(a*a*a*a)-a*a*a)%Z in H1 by ring. replace (a*a*(11*a))%Z with (11*(a*a*a))%Z in H2 by ring.
 revert E H1 H2 H3 P3. generalize (a*a*a*Y)%Z,(a*a*Y)%Z,(a*a*a*a)%Z,(a*a*a)%Z. clear. intros. lia.
Qed.
Theorem chooses_full k q : (7<=k)%nat -> fullFour k q -> mergeFull k (20+8*(q+2)) (3+2*(q+2)).
Proof.
 intros K H. pose proof (fourth_date k q K (full_multiplier _ _ H)) as E.
 pose proof (proj1 (turn_spec k K)). pose proof (mature_room k K).
 set (i:=(20+8*(q+2))%nat). set (t:=(3+2*(q+2))%nat).
 assert (A:largeExp k i t) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A (i+6)%nat (S (S t)) ltac:(clear;lia)) as V.
 split;[exact (fourth_break k q K (full_multiplier _ _ H))|]. split;[exact V|].
 destruct (four_amounts k i t ltac:(clear -K;lia) A) as (_ & _ & D & _).
 assert (U:amount k i t=measured k q) by apply meter_formula. rewrite U in D.
 pose proof (lin3e92_inv.valOKh_exp k ltac:(clear - K;lia) _ _ V) as Ex.
 assert (P0:(0<2^pK k)%Z) by (apply Z.pow_pos_nonneg;unfold pK;clear;lia).
 destruct (lin3v04_band.deficit_Y k (i+6) (2+S (S t)) ltac:(clear - K;lia) ltac:(clear;lia) Ex) as (z & Z0 & Uz & H3 & ->).
 unfold amount in D. rewrite Z0 in D.
 pose proof (proj1 (lin3e134_tok.A_big k ltac:(clear - K;lia))) as Ab.
 pose proof (lin3e134_tok.u_le k ltac:(clear - K;lia)) as Ul.
 apply (full_arith (2^pK k) (5*z+2)).
 - clear - Ab. lia.
 - clear - Uz. lia.
 - rewrite D. unfold fullFour in H. cbv zeta in H. clear - H. lia.
 - rewrite H3. pose proof (Z.mul_nonneg_nonneg (2^pK k) (5*z+2) ltac:(clear - P0;lia) ltac:(clear - Uz;lia)) as Q1.
   clear - Q1 Ul Uz P0. lia.
Qed.
Theorem fullcap k q :
 (3<=k)%nat -> mergeFull k (20+8*(q+2)) (3+2*(q+2)) ->
 Z.of_N (externalGap k q)<=64*p4 (upperP k).
Proof.
 intros K H.
 pose proof (full_ceiling k _ _ K H) as X. cbv zeta in X.
 replace (20+8*(q+2))%nat with (20+8*S q+8)%nat in X by lia.
 replace (3+2*(q+2))%nat with (S (S (3+2*S q))) in X by lia.
 unfold externalGap. fold (tokenPrice k q) in X.
 set (T:=tokenPrice k q) in *.
 assert (P:0<=p4 (upperP k)) by (rewrite p4_eq;apply Z.pow_nonneg;lia).
 assert (Dv:T/15<=64*p4 (upperP k)-4) by (apply Z.div_le_upper_bound;lia).
 assert (Mx:Z.of_N (Z.to_N (4+T/15))<=Z.max 0 (4+T/15)) by (destruct (4+T/15);cbn;lia).
 lia.
Qed.

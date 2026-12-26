From L3 Require lin3e134_tok lin3e221_blocks lin3e221_full lin3e224_class lin3e27_geo lin3e308_factor lin3e308_gate lin3e308_test lin3e525_relay lin3e547_amount lin3e699_bound lin3e699_guard lin3e699_space lin3e83_law lin3e92_inv.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e525_relay lin3e547_amount.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e699_bound lin3e699_space lin3e308_factor lin3e134_tok lin3e221_full lin3e221_blocks lin3e92_inv.
Local Open Scope Z_scope.
Definition measured k q := Yq k 20 5*lam2^Z.of_nat (q+2).
Definition fourthBand k q :=
 let x:=1021*256*1021*measured k q in 5*x<2^pK k<=160*x.
Lemma charge_rise k i j :
 (i<j)%nat -> lam2*charge k i<=charge k j.
Proof.
 intro L. unfold charge.
 replace (lam2*(160*1021*256*1021*(Yq k 20 5*lam2^Z.of_nat (i+2)))) with
  (160*1021*256*1021*(Yq k 20 5*(lam2*lam2^Z.of_nat (i+2)))) by ring.
 apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_l.
 - refine (Z.le_trans _ _ _ _ (proj1 (firstY k))). apply Z.pow_nonneg;lia.
 - rewrite <-Z.pow_succ_r by lia. apply Z.pow_le_mono_r;[unfold lam2;lia|lia].
Qed.
Theorem fourth_date k q :
 (7<=k)%nat -> fourthBand k q -> lastTurn k=q.
Proof.
 intros K H. unfold fourthBand in H. cbv zeta in H.
 assert (F:charge k q=160*(1021*256*1021*measured k q)) by (unfold charge,measured;ring).
 destruct (turn_spec k K) as (_ & X & B). unfold turnsOK in X,B. apply Z.ltb_ge in X.
 destruct (Nat.lt_trichotomy (lastTurn k) q) as [D|[D|D]];[|exact D|].
 - pose proof (charge_rise k _ _ D). unfold lam2 in H0. lia.
 - specialize (B q D). apply Z.ltb_lt in B. lia.
Qed.
Definition fourthFailure k i t :=
 mergeOK k i t /\ mergeOK k (i+2) (S t) /\ enables k (i+4) (S t) /\
 enables k (i+6) (S (S t)) /\ ~mergeOK k (i+6) (S (S t)).
Theorem fourth_break k q :
 (7<=k)%nat -> fourthBand k q ->
 fourthFailure k (20+8*(q+2)) (3+2*(q+2)).
Proof.
 intros K H. pose proof (fourth_date k q K H) as E.
 pose proof (proj1 (turn_spec k K)). pose proof (mature_room k K).
 set (i:=(20+8*(q+2))%nat). set (t:=(3+2*(q+2))%nat).
 assert (A:largeExp k i t) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A) as V.
 destruct (four_amounts k i t ltac:(lia) A) as (B & C & D & _).
 assert (U:amount k i t=measured k q) by (apply meter_formula).
 pose proof (V (i+4)%nat (S t) ltac:(lia)) as F.
 pose proof (V (i+6)%nat (S (S t)) ltac:(lia)) as G.
 unfold fourthBand in H. cbv zeta in H. unfold fourthFailure.
 rewrite !merge_amount by (try lia;apply V;lia).
 unfold enables.
 rewrite (cross_Y k ltac:(lia) (i+4) (2+S t) ltac:(lia) (valOKh_exp k ltac:(lia) _ _ F)).
 rewrite (cross_Y k ltac:(lia) (i+6) (2+S (S t)) ltac:(lia) (valOKh_exp k ltac:(lia) _ _ G)).
 fold (amount k (i+4) (S t)) (amount k (i+6) (S (S t))).
 pose proof (valOKh_valOK k ltac:(lia) _ _ F). pose proof (valOKh_valOK k ltac:(lia) _ _ G).
 intuition lia.
Qed.

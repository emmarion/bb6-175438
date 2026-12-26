From L3 Require lin3e93_sweep lin3e98_real.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e70_chk lin3e70_step lin3e72_join lin3e72_ind lin3e72_climb lin3e76_stop lin3e84_even lin3e84_seq lin3e140_dth lin3e140_val.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma head_zero_room m b : Nat.odd m = true ->
  4096 * 16 ^ Z.of_nat (lp (seqL m)) <= a2L m b.
Proof.
  intro H. assert (E : Nat.even m = false) by (unfold Nat.odd in H; now apply negb_true_iff).
  pose proof (valL m b) as V.
  unfold a2L. unfold hL. rewrite E, lin3e93_sweep.p4_eq.
  replace (1 - Z.of_nat 0) with 1 by reflexivity. rewrite Z.mul_1_l.
  unfold qS in *. replace (S (2 * lp (seqL m) + 5)) with (2 * lp (seqL m) + 6)%nat by lia.
  rewrite p16_4, (proj1 (proj2 (lin3e98_real.pw_split _))). lia.
Qed.
Section Even.
Variables (m : nat) (b : N).
Hypothesis Ho : Nat.odd m = true.
Local Notation l := (seqL m).
Local Notation p := (lp (seqL m)).
Local Notation k := (lin3e63_step.kOf (seqL m)).
Local Notation c := (lc (seqL m)).
Local Notation gA := (lgA (seqL m)).
Local Notation gB := (lgB (seqL m)).
Lemma stack_even :
  map N.to_nat (pinchK m) = K1Z p c k gA gB ++ map N.to_nat (lTkA l).
Proof.
  destruct (n_ev m Ho) as [Hm He].
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (evC_real (S m) l Hm He HR) as HC.
  destruct (evC_facts _ _ _ _ _ _ _ HC) as (Hp & _ & HgA & HgB & HCs & Haff & HmR & _).
  assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  rewrite (pinchK_even m E), !map_app, (deb_dstk p c gA gB ltac:(lia) HgA HgB HCs k Haff).
  assert (ER : N.to_nat (reTokE l) = (3 + Z.to_nat (mRE p c k gA gB))%nat) by (unfold reTokE; lia).
  cbn [map]. rewrite ER. reflexivity.
Qed.
End Even.

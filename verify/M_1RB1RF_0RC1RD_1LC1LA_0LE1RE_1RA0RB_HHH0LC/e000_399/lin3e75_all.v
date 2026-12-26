From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e65_const lin3e69_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e72_ind lin3e72_join lin3e74_seq lin3e75_word.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma e75_lin n : (N.of_nat n + 1 <= 4 ^ N.of_nat n)%N.
Proof.
  induction n as [|n IH]; [cbn; lia|]. rewrite Nat2N.inj_succ, N.pow_succ_r'. lia.
Qed.
Lemma seq_sizes n : forall jw, (n + 6 <= jw)%nat -> (jw <= n + 7)%nat ->
  Base (lp (seqL n)) (n + 6) jw /\ (N.of_nat (S (lp (seqL n))) <= 3 * 4 ^ N.of_nat (n + 4))%N.
Proof.
  intros jw J1 J2. destruct (memo_seq_closed n) as (_ & HN & HL & _).
  pose proof (lev_pa (S n) (seqL n) ltac:(lia) HN HL) as Pa.
  pose proof (lev_a4 (S n) (seqL n) ltac:(lia) HN HL) as A4.
  pose proof (e75_lin n) as Ln.
  assert (Hq : Z.of_N (4 ^ N.of_nat n) = 4 ^ Z.of_nat n) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  rewrite !Nat2Z.inj_succ, !Z.pow_succ_r in A4 by lia.
  assert (E6 : (4 ^ N.of_nat (n + 6) = 4096 * 4 ^ N.of_nat n)%N).
  { replace (n + 6)%nat with (6 + n)%nat by lia. rewrite Nat2N.inj_add, N.pow_add_r. reflexivity. }
  assert (E4 : (4 ^ N.of_nat (n + 4) = 256 * 4 ^ N.of_nat n)%N).
  { replace (n + 4)%nat with (4 + n)%nat by lia. rewrite Nat2N.inj_add, N.pow_add_r. reflexivity. }
  unfold Base. rewrite E6, E4.
  set (q := (4 ^ N.of_nat n)%N) in *. set (qz := 4 ^ Z.of_nat n) in *. set (a := aL (S n)) in *. set (p := lp (seqL n)) in *.
  clearbody q qz a p. repeat split; lia.
Qed.
Theorem wins_all n : winsN n (jwN n) = true.
Proof.
  unfold winsN, jwN. destruct (Nat.even n) eqn:Ev.
  - apply Nat.even_spec in Ev. destruct Ev as [h' Eh].
    destruct (seq_sizes n (n + 7) ltac:(lia) ltac:(lia)) as [HB Hp].
    replace ((n + 7 + 2) / 2)%nat with (h' + 1 + 3)%nat by (rewrite Eh; apply Nat.div_unique with 1%nat; lia).
    replace (n + 3)%nat with (S (2 * (h' + 1))) by lia. replace (n + 7)%nat with (2 * (h' + 1) + 5)%nat in * by lia.
    apply wins_odd; [lia | exact HB |]. replace (S (S (2 * (h' + 1)))) with (n + 4)%nat by lia. exact Hp.
  - assert (Od : Nat.odd n = true) by (unfold Nat.odd; rewrite Ev; reflexivity).
    apply Nat.odd_spec in Od. destruct Od as [h' Eh].
    destruct (seq_sizes n (n + 6) ltac:(lia) ltac:(lia)) as [HB Hp].
    replace ((n + 6 + 2) / 2)%nat with (h' + 2 + 2)%nat by (rewrite Eh; apply Nat.div_unique with 1%nat; lia).
    replace (n + 3)%nat with (2 * (h' + 2))%nat by lia.
    assert (EJ : (2 * (h' + 2) + 3)%nat = (n + 6)%nat) by lia.
    pose proof (wins_even (h' + 2) (lp (seqL n)) (n + 6) ltac:(lia)) as W. rewrite EJ in W.
    replace (S (2 * (h' + 2))) with (n + 4)%nat in W by lia. exact (W HB Hp).
Qed.

From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3e16_child lin3e65_const.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e67_step lin3e70_step lin3e72_run lin3e72_ind lin3e84_seq lin3e76_num lin3e76_stop lin3e95_end lin3e96_ind lin3e106_ev lin3e106_link lin3e136_gap lin3e140_dth lin3e82_step lin3e82_word lin3e93_sweep lin3e17_any lin3e72_join.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition sizeC m := (4 * lp (seqL m) + 11)%nat.
Definition scale m := FF (2 * lp (seqL m) + 4).
Definition landing m b := tAS m - eAz (S (S m)) - a2L m b - 2
                            - 4 ^ Z.of_nat (S (sizeC m)) - 3 * Z.of_nat (sizeC m) - 3.
Lemma scale_square m : 4 ^ Z.of_nat (S (sizeC m)) = scale m ^ 2.
Proof. unfold scale, FF, sizeC. rewrite <- Z.pow_mul_r by lia. f_equal. lia. Qed.
Lemma scale_q m : 4 ^ Z.of_nat (S (qS m)) = scale m.
Proof. unfold scale, FF, qS. f_equal. lia. Qed.
Section Even.
Variables (m : nat) (b : N).
Hypothesis Ho : Nat.odd m = true.
Local Notation l := (seqL m).
Local Notation F := (scale m).
Local Notation Fb := (FbStop m b).
Lemma a2_even_form :
  a2L m b = KspE (S m) l + 2 * Z.of_nat (qS m) + 6 + Ew (ZL m b) + F.
Proof.
  assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (FbStop_real m b E) as HF.
  pose proof (ksp_even (S m) l Hm He (memo_seq_closed m) Fb HF) as EK.
  destruct (spec_seq_even m Ho Fb HF) as (ES & _ & _ & EL & _).
  unfold a2L. rewrite lin3e93_sweep.p4_eq, scale_q.
  unfold ZL, hL, nsL, specL. rewrite E, ES.
  rewrite cl_P by (try discriminate; reflexivity). rewrite EL.
  change (hc [0%nat]) with 3%nat. change (tlen (kT KE)) with 0%nat.
  change (1 - Z.of_nat 0) with 1. rewrite Z.mul_1_l. unfold qS.
  lia.
Qed.
Lemma a2_even_bound : a2L m b <= 3 * F /\ a2L m b mod 4 = 0.
Proof.
  assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (FbStop_real m b E) as HF.
  destruct (EV_mod4 (S m) l Hm He HR Fb HF) as [EV _].
  destruct (lin3e76_num.atoms (S m) l Hm He HN HL) as (_ & EQ & _).
  destruct (EV_bds (S m) l Hm He HN HL) as (_ & E1 & _).
  destruct (factsE (S m) l Hm He HN HL) as (P & A & L & _ & _ & Z1 & _ & _ & Q0 & Q1 & FQ & _).
  fold (scale m) in FQ.
  destruct (specL_form m b) as (_ & _ & _ & EL).
  pose proof (Ew_ub (ZL m b)) as V. rewrite EL, scale_q in V.
  destruct (Ew_4 (ZL m b)) as [v Ev].
  rewrite a2_even_form. unfold KspE, qS. split; lia.
Qed.
End Even.
Lemma large_counter (F p z a L V T : Z) :
  21 <= a -> p = 46*a+12 -> 15*p <= L -> 3*L+1 <= F ->
  -61*L-1540*a-480 <= 10*z -> 0 <= V ->
  15*T = 22*F^2 - 120*(2*p+4+3)*(F+1) - 127 - 30*F*(80*a+28-8*p-30)
        + 5*(3*(64*z+416*L+8888*a+2714) + 3*(V-80*a-26) + 2*F+60*p+238)+90 ->
  F^2 + 10*F <= T.
Proof.
  intros. assert (A : 120*(2*p+4+3)*(F+1) <= 6*F*(F+1)).
  { apply Z.mul_le_mono_nonneg_r; lia. }
  assert (B : 30*F*(80*a+28-8*p-30) <= 30*F*0) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (C : 500*F <= F*F) by (apply Z.mul_le_mono_nonneg_r; lia).
  replace (6*F*(F+1)) with (6*F^2+6*F) in A by ring.
  replace (F*F) with (F^2) in C by ring. lia.
Qed.
Theorem landing_bound m b : Nat.odd m = true ->
  100 * Z.of_nat (sizeC m) + 100 <= scale m /\
  scale m <= landing m b /\ landing m b mod 4 = 0.
Proof.
  intro Ho. assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (FbStop_real m b E) as HF.
  pose proof (tA_even (S m) (seqL m) Hm He HR _ HF) as ET.
  pose proof (tA_mod4 (S m) (seqL m) Hm He HR _ HF) as M.
  destruct (factsE (S m) (seqL m) Hm He HN HL) as (P & A & L & L1 & Z0 & Z1 & V & _ & Q0 & Q1 & FQ & _).
  fold (scale m) in FQ, ET.
  replace (Z.of_nat (2 * lp (seqL m) + 4)) with (2 * Z.of_nat (lp (seqL m)) + 4) in ET by lia.
  assert (LB : scale m ^ 2 + 10 * scale m <= tAzE (seqL m)).
  { eapply large_counter; [exact A|exact P|exact L|lia|exact Z0| |exact ET]. lia. }
  destruct (a2_even_bound m b Ho) as [UB R].
  unfold landing. rewrite scale_square, (tAS_oddm m E).
  assert (AM : aL (S (S m)) mod 4 = 1) by (unfold aL; cbn [Lp]; lia).
  assert (FM : scale m ^ 2 mod 4 = 0).
  { rewrite FQ. replace ((4096 * 16 ^ Z.of_nat (lp (seqL m))) ^ 2) with
      (4 * (4194304 * (16 ^ Z.of_nat (lp (seqL m))) ^ 2)) by ring. lia. }
  unfold sizeC, eAz. split; [lia|]. split.
  - assert (0 <= aL (S (S m))) by (unfold aL; lia). lia.
  - clear - M R AM FM. rewrite Nat2Z.inj_add, Nat2Z.inj_mul. lia.
Qed.

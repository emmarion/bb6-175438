From L3 Require lin3e0_fastphi lin3e116_abs lin3e17_law lin3e196_room lin3e196_train lin3e758_cash lin3i08_pass.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e16_child lin3e17_val lin3e65_const.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e67_step lin3e70_step lin3e72_run lin3e72_ind lin3e76_stop lin3e106_ev lin3e106_link lin3e107_cfold lin3e140_gap lin3e72_join lin3e196_num.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma small_counter (F Q p z a L V T : Z) :
  21 <= a -> p = 46*a+12 -> 15*p <= L -> 3*L+1 <= Q -> F = 4096*Q ->
  z <= 0 -> 0 <= V -> V <= 30736*Q ->
  15*T = 22*F^2 - 120*(2*p+4+3)*(F+1) - 127 - 30*F*(80*a+28-8*p-30)
        + 5*(3*(64*z+416*L+8888*a+2714) + 3*(V-80*a-26) + 2*F+60*p+238)+90 ->
  T + 1000*a + 1000 <= 2*F^2.
Proof.
  intros A P L1 L2 EF Z0 V0 V1 ET.
  assert (B : 30*F*(8*p+2-80*a) <= 30*F*Q) by (apply Z.mul_le_mono_nonneg_l; lia).
  replace (30*F*Q) with (30*(F*Q)) in B by ring.
  assert (C : 0 <= 120*(2*p+4+3)*(F+1)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (D : 4096*F <= F*F) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (E : F*Q*4096 = F*F) by (rewrite EF; ring).
  replace (F^2) with (F*F) in * by ring.
  replace (30*F*(80*a+28-8*p-30)) with (-(30*F*(8*p+2-80*a))) in ET by ring.
  set (x := 30*F*(8*p+2-80*a)) in *. set (y := 120*(2*p+4+3)*(F+1)) in *.
  set (ff := F*F) in *. set (fq := F*Q) in *. clearbody x y ff fq. lia.
Qed.
Theorem landing_upper m b : Nat.odd m = true -> landing m b <= 3 * scale m ^ 2.
Proof.
  intro Ho. assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (FbStop_real m b E) as HF.
  pose proof (tA_even (S m) (seqL m) Hm He HR _ HF) as ET.
  destruct (factsE (S m) (seqL m) Hm He HN HL) as (P & A & L & L1 & Z0 & Z1 & V & V1 & Q0 & Q1 & FQ & _).
  fold (scale m) in FQ, ET.
  replace (Z.of_nat (2 * lp (seqL m) + 4)) with (2 * Z.of_nat (lp (seqL m)) + 4) in ET by lia.
  assert (UB : tAzE (seqL m) + 1000 * aL (S m) + 1000 <= 2 * scale m ^ 2).
  { eapply small_counter; [exact A|exact P|exact L|exact Q0|exact FQ| | |exact V1|exact ET]; lia. }
  pose proof (lin3e140_gap.a2L_lb m b) as LB.
  unfold landing. rewrite scale_square, (tAS_oddm m E).
  assert (AM : aL (S (S m)) = 4 * aL (S m) + 1) by (unfold aL; cbn [Lp]; lia).
  assert (SQ : 0 <= scale m ^ 2) by (apply Z.pow_even_nonneg; exists 1%Z; reflexivity).
  unfold eAz. rewrite AM. lia.
Qed.
Lemma train_length q : Z.of_nat (lin3e107_cfold.tlenN (lin3e17_val.dtsN q)) <= 4 * 4 ^ Z.of_nat q - 4.
Proof.
  induction q as [|q IH]; [cbn; lia|].
  rewrite lin3e116_abs.dtsN_S. cbn [lin3e107_cfold.tlenN].
  rewrite lin3e0_fastphi.LpF_eq. pose proof (lin3e17_law.LpN_Z q) as L.
  rewrite !Nat2Z.inj_succ, !Z.pow_succ_r in * by lia.
  pose proof (Z.pow_pos_nonneg 4 (Z.of_nat q) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma trv_upper p I : lin3e116_abs.trv p I <= 4 ^ Z.of_nat p * (I + 2).
Proof.
  pose proof (lin3e116_abs.trv_closed p I) as C.
  pose proof (Z.pow_nonneg 16 (Z.of_nat p) ltac:(lia)).
  set (x := 4 ^ Z.of_nat p * I) in *.
  replace (15 * 4 ^ Z.of_nat p * I) with (15 * x) in C by (unfold x; ring).
  replace (4 ^ Z.of_nat p * (I + 2)) with (x + 2 * 4 ^ Z.of_nat p) by (unfold x; ring).
  clearbody x. lia.
Qed.
Theorem start_parts m b : Nat.odd m = true ->
  lin3i08_pass.startMeter m b <= 48 * scale m ^ 3 + 37 * scale m.
Proof.
  intro Ho.
  destruct (a2_even_bound m b Ho) as [A2 _].
  destruct (lin3e196_num.landing_bound m b Ho) as (S100 & _ & _).
  pose proof (landing_upper m b Ho) as LU.
  pose proof (lin3e196_room.train_room m b) as GR.
  pose proof (lin3e758_cash.cash_pos (lin3e196_train.sweptC m b)) as CP.
  pose proof (train_length (S (S (lin3e196_train.shortP m)))) as TL.
  pose proof (trv_upper (S (lin3e196_train.shortP m))
    (lin3e116_abs.I1of (landing m b) (lin3e196_train.shortP m))) as TU.
  assert (F16 : scale m = 16 * 4 ^ Z.of_nat (S (lin3e196_train.shortP m))).
  { unfold scale, FF, lin3e196_train.shortP.
    replace (Z.of_nat (2 * lp (seqL m) + 4 + 2)) with (2 + Z.of_nat (S (2 * lp (seqL m) + 3))) by lia.
    rewrite Z.pow_add_r by lia. reflexivity. }
  assert (F4 : 4 ^ Z.of_nat (S (S (lin3e196_train.shortP m))) = 4 * 4 ^ Z.of_nat (S (lin3e196_train.shortP m))).
  { rewrite (Nat2Z.inj_succ (S _)), Z.pow_succ_r by lia. reflexivity. }
  assert (AP : 0 <= aL (S (S m))) by (unfold aL; lia).
  unfold lin3i08_pass.startMeter, lin3e196_train.budget, lin3e196_train.dead, lin3e758_cash.delta,
    lin3e196_train.sweptC, lin3e196_train.sweptI, eAz.
  cbn [snd lin3e107_cfold.olen1].
  unfold lin3e116_abs.I1of in *. rewrite F4 in *.
  set (u := 4 ^ Z.of_nat (S (lin3e196_train.shortP m))) in *.
  set (F := scale m) in *.
  assert (UP : 0 < u) by (unfold u; apply Z.pow_pos_nonneg; lia).
  set (I := 4 * landing m b + 4 - (2 * (4 * u) - 2)) in *.
  assert (IB : I + 2 <= 12 * F ^ 2) by (unfold I; lia).
  pose proof (Z.mul_le_mono_nonneg_l _ _ u ltac:(lia) IB) as M.
  replace (u * (12 * F ^ 2)) with (12 * (u * F ^ 2)) in M by ring.
  assert (F3 : 16 * (u * F ^ 2) = F ^ 3) by (rewrite F16; ring).
  set (t := lin3e116_abs.trv _ I) in *. set (w := u * (I + 2)) in *. set (v := u * F ^ 2) in *.
  set (c := lin3e758_cash.cash _) in *. set (g := lin3e140_gap.gd2L m b) in *.
  set (n := lin3e107_cfold.tlenN _) in *. set (f3 := F ^ 3) in *.
  rewrite Nat2Z.inj_add, Nat2Z.inj_add, N_nat_Z, Z2N.id by (unfold g; lia). change (Z.of_nat 14) with 14.
  clearbody t w v c g n f3 I u. clear - A2 S100 TL TU M F3 CP GR F16 UP AP. lia.
Qed.
Theorem start_cap m b : Nat.odd m = true ->
  lin3i08_pass.startMeter m b <= 4 ^ (6 * Z.of_nat (lp (seqL m)) + 21).
Proof.
  intro Ho. refine (Z.le_trans _ _ _ (start_parts m b Ho) _).
  destruct (lin3e196_num.landing_bound m b Ho) as (S100 & _ & _).
  assert (E : 4 ^ (6 * Z.of_nat (lp (seqL m)) + 21) = 64 * scale m ^ 3).
  { unfold scale, FF. rewrite <- Z.pow_mul_r by lia. change 64 with (4 ^ 3). rewrite <- Z.pow_add_r by lia.
    f_equal. lia. }
  rewrite E. assert (P : 0 <= Z.of_nat (sizeC m)) by lia.
  set (F := scale m) in *. clearbody F.
  assert (X : 37 * F <= F * F * F) by nia.
  replace (F ^ 3) with (F * F * F) by ring. lia.
Qed.

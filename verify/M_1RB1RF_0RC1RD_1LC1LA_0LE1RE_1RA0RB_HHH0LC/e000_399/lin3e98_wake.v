From BusyCoq Require BB62 Helper TM.
From L3 Require lin3r13_tlaw.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_val lin3e17_any lin3e48_abse lin3e82_word lin3e50_sweep lin3e50_vmap lin3e51_wakef lin3e98_frz0 lin3e98_train.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition Iwk (h q p : nat) (E : Z) : Z := 8 * (1 + Z.of_nat h) * 4 ^ Z.of_nat q - 2 * 4 ^ Z.of_nat (S p) - 2 - 2 * E.
Definition wakeV (h q p : nat) (E : Z) : Z := 16 * absI (Iwk h q p E) (dtsN p) + 16.
Lemma six_Lp p : 6 * Z.of_nat (Lp p) = 2 * 4 ^ Z.of_nat (S p) - 2.
Proof. pose proof (lin3r13_tlaw.LpN_Z p) as H. rewrite LpN_eq, nat_N_Z in H. lia. Qed.
Theorem wake_law h w G p (g : nat) : (h <= 1)%nat -> w <> [] -> (1 <= p)%nat -> (G mod 4 = 0)%N ->
  let q := length w in let E := Ew w - Z.of_N G in
  0 <= E ->
  2 * E + 4 * (Z.of_nat (mf0 q) + 1) + 12 * Z.of_nat q + 16 <= 8 * 4 ^ Z.of_nat q * (Z.of_nat h + 1) ->
  (4 * (mf0 q + 1) + 12 * q + 12 <= 6 * Lp p)%nat ->
  4 ^ Z.of_nat p + 12 * Z.of_nat (q + p + 3) <= Iwk h q p E ->
  (12 * (q + p + 3) <= g)%nat ->
  exists Z k ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (q + p + 3)%nat /\ Ew Z + Z.of_nat ck = wakeV h q p E /\
    (ck <= 12 * (q + p + 3))%nat /\ (exists m, ck = 4 * m)%nat /\
    forall l n rr, cfgR l n (regP [h] w) (tc tE *> [S0]^^(N.to_nat G) *> fzB p ([S0]^^(Nfz p + g) *> rr)) -[tm]->+
                   cfgR l (3 * k + n) (regP [] Z) (tc t1 *> [S0]^^(g - ck) *> rr).
Proof.
  intros Hh Hne Hp HG q E HE HS HR HI Hg.
  assert (HU : Forall (fun x => (x <= 1)%nat) [h]) by (constructor; [exact Hh|constructor]).
  destruct (jumpE [h] HU tE (or_introl eq_refl) w G Hne ltac:(rewrite HG; fold E; lia)) as (X & j0 & LX & EX & _ & R0).
  rewrite HG in EX, R0. replace (Ew w - Z.of_N G + Z.of_N 0) with E in EX by (unfold E; lia).
  destruct (frozen_tE_g0_law_hd p Hp (Nfz p) g (frz_room0 p) h X Hh ltac:(lia) ltac:(rewrite LX, EX; exact HS) ltac:(rewrite LX; exact HR))
    as (Z1 & k1 & c1 & A1 & A2 & A3 & A4 & A5 & R1).
  rewrite LX in A3, A4, A5. fold q in A3, A4, A5.
  unfold Eh, hv in A4. rewrite A3, LX in A4. fold q in A4. rewrite !p4S in A4.
  destruct (Ew_mod4 Z1) as [mz EZ]. destruct (Ew_mod4 X) as [mx EmX].
  pose proof (six_Lp p) as E6. pose proof (p4pos q) as HQ. pose proof (p4pos p) as HPp. rewrite p4S in E6.
  set (G1 := N.of_nat (6 * Lp p - c1)).
  assert (HG1 : (G1 mod 4 = 2)%N).
  { assert (EG : G1 = (2 + N.of_nat (Z.to_nat ((6 * Z.of_nat (Lp p) - 2 - Z.of_nat c1) / 4)) * 4)%N).
    { assert (ED : 6 * Z.of_nat (Lp p) - 2 - Z.of_nat c1 = 4 * (2 * 4 ^ Z.of_nat p - 1 - (- 2 * mx + 2 * Z.of_nat h * 4 ^ Z.of_nat q - 1 + 2 * 4 ^ Z.of_nat q - mz))) by lia.
      rewrite ED, Z.mul_comm, Z.div_mul by lia. unfold G1. lia. }
    rewrite EG, N.Div0.mod_add. reflexivity. }
  assert (EG1 : Z.of_N G1 = 6 * Z.of_nat (Lp p) - Z.of_nat c1) by (unfold G1; lia).
  assert (EI : Ew Z1 - Z.of_N G1 = Iwk h q p E) by (unfold Iwk; rewrite p4S; lia).
  assert (HZ1 : Z1 <> []) by (intro E0; rewrite E0 in A3; cbn in A3; lia).
  destruct (dead_law [] Z1 G1 p g eq_refl HZ1 HG1 ltac:(rewrite EI, A3; replace (1 + q + p + 2)%nat with (q + p + 3)%nat by lia; exact HI)
              ltac:(rewrite A3; lia)) as (Z & k & ck & B1 & B2 & B3 & B4 & B5 & B6 & R2).
  rewrite A3 in B3, B5. rewrite EI in B4.
  exists Z, (k + k1 + j0)%nat, ck. split; [exact B1|]. split; [exact B2|]. split; [lia|]. split; [exact B4|]. split; [lia|]. split; [exact B6|].
  intros l n rr. eapply evstep_progress_trans; [apply R0|]. change (N.to_nat 0) with 0%nat. cbn [lpow Str_app].
  eapply progress_evstep_trans; [apply R1|]. unfold fbehind0.
  replace (6 * Lp p - c1)%nat with (N.to_nat G1) by (unfold G1; lia).
  replace (3 * (k + k1 + j0) + n)%nat with (3 * k + (3 * k1 + (3 * j0 + n)))%nat by lia. apply R2.
Qed.
Theorem wake_rden q hb w n G p g2 : okG w -> (1 <= idx w)%N -> length w = q -> (1 <= p)%nat -> (G mod 4 = 0)%N ->
  let E := Ew w - Z.of_N G in let h := hdd hb in
  0 <= E ->
  2 * E + 4 * (Z.of_nat (mf0 q) + 1) + 12 * Z.of_nat q + 16 <= 8 * 4 ^ Z.of_nat q * (Z.of_nat h + 1) ->
  (4 * (mf0 q + 1) + 12 * q + 12 <= 6 * Lp p)%nat ->
  4 ^ Z.of_nat p + 12 * Z.of_nat (q + p + 3) <= Iwk h q p E ->
  (N.of_nat (Nfz p + 12 * (q + p + 3)) <= g2)%N ->
  exists Z n' ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (q + p + 3)%nat /\ Ew Z + Z.of_N ck = wakeV h q p E /\
    (ck <= 12 * N.of_nat (q + p + 3))%N /\ (ck mod 4 = 0)%N /\
    vof (FE (q + p + 3) t1, idx Z, n') = VS 0 false (q + p + 3) 0 (wakeV h q p E - Z.of_N ck) (n' + cellsW Z) /\
    forall l rr, rden (FO q tE, stOf q hb (idx w), n) l ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> rr)) -[tm]->+
                 rden (FE (q + p + 3) t1, idx Z, n') l ([S0]^^(N.to_nat (g2 - N.of_nat (Nfz p) - ck)) *> rr).
Proof.
  intros Hok H1 HL Hp HG E h HE HS HR HI Hg2. subst E h.
  assert (Hne : w <> []).
  { intro E0. subst w. destruct (okG_blk [] Hok) as (_ & Hlt & _). cbn [length LpN] in Hlt. lia. }
  set (g := (N.to_nat g2 - Nfz p)%nat).
  pose proof (wake_law (hdd hb) w G p g ltac:(destruct hb; cbn; lia) Hne Hp HG) as WL. cbv zeta in WL. rewrite HL in WL.
  destruct (WL HE HS HR HI ltac:(unfold g; lia)) as (Z & k & ck & B1 & B2 & B3 & B4 & B5 & (m & B6) & R).
  exists Z, (N.of_nat (3 * k + N.to_nat n)), (N.of_nat ck).
  split; [exact B1|]. split; [exact B2|]. split; [exact B3|]. split; [rewrite nat_N_Z; exact B4|]. split; [lia|].
  split; [rewrite B6; replace (N.of_nat (4 * m)) with (N.of_nat m * 4)%N by lia; apply N.Div0.mod_mul|].
  split.
  { rewrite (vof_E (q + p + 3) t1 Z _ B1 B3). cbn [kindOf]. f_equal. rewrite Ew_Ev. rewrite nat_N_Z. lia. }
  intros l rr. unfold rden.
  destruct (reg_phi q hb w Hok HL H1) as [E1 _].
  change (fst (phiFN (FO q tE) (stOf q hb (idx w)))) with (fst (phiFN (FO q t1) (stOf q hb (idx w)))). rewrite E1.
  change (snd (phiFN (FO q tE) (stOf q hb (idx w)))) with tE.
  destruct (regE_phi (q + p + 3) Z B1 B3) as [E2 E3]. rewrite E2, E3.
  replace (N.to_nat g2) with (Nfz p + g)%nat by (unfold g; lia).
  replace (N.to_nat (g2 - N.of_nat (Nfz p) - N.of_nat ck)) with (g - ck)%nat by (unfold g; lia).
  rewrite Nat2N.id. exact (R l (N.to_nat n) rr).
Qed.

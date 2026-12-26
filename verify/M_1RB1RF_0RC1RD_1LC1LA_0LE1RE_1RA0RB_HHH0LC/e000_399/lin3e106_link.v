From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e58_hand lin3m2_ahalf lin3w_episodes lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d18_frame lin3e16_child lin3s7_blk lin3e25_body lin3e65_const lin3e35_kap lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e72_ind lin3e55_chk lin3e69_stop lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e16_res lin3e21_res lin3e50_sweep lin3e95_wake lin3e51_vseg lin3e51_wakef lin3c3_marker lin3e106_cons lin3e106_ev lin3e84_seq lin3e77_real lin3e91_sweep lin3e72_join lin3e76_stop lin3e76_num lin3e70_step lin3e96_ind lin3e101_hand lin3e101_link.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma tAS_oddm m : Nat.even m = false -> tAS m = tAzE (seqL m).
Proof. intro E. unfold tAS. rewrite E. reflexivity. Qed.
Lemma qL_val m : qL m = (4 * lp (seqL m) + 11)%nat.
Proof. unfold qL. rewrite lp_S. lia. Qed.
Lemma FbStop_real m Fb1 : Nat.even m = false -> FbReal (S m) (seqL m) (FbStop m Fb1).
Proof.
  intro Em. destruct (even_S m Em) as [He Hm]. pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (lin3e69_stop.kOf_ge2 (S m) (seqL m) ltac:(lia) HN HL) as K2.
  pose proof (FbK_real (S m) (seqL m) Hm He HR 0 ltac:(lia) Fb1) as X. rewrite Nat.sub_0_r in X. exact X.
Qed.
Lemma LamOf_E m g I Zc : Nat.even m = false -> Z.of_N Zc = ZcE (S m) (seqL m) g I -> LamOf m Zc = LamE (S m) (seqL m) g I.
Proof. intros Em EZ. unfold LamOf, LamE. rewrite (tAS_oddm m Em), EZ. reflexivity. Qed.
Theorem even_end_to_sweep m Fb1 Ktop W0 r0 g h rr : Nat.even m = false -> Fin rr ->
  let l := seqL m in let p := lp l in let P0 := P0K (S m + 2) in let nn := (kOf l - i0K (S m + 2))%nat in
  let Fb := FbStop m Fb1 in
  let rhoa := rk P0 (dK (S m + 2)) (G0K (S m + 2)) nn in let na := nk P0 (dK (S m + 2)) (G0K (S m + 2)) nn in
  let Wa := Wk P0 (dK (S m + 2)) (G0K (S m + 2)) nn in
  let G1 := G1F p (ost2 (oE l Fb)) in let F2 := Fb2F p (ost3 (oE l Fb)) in
  let V := 16 * absIseg 0 (2 * p + 3) (Iw p (YF (S (S p)) p G1 F2) (GK (S m + 2) (kOf l))) + 16 in
  let q := (4 * p + 11)%nat in let b := N.to_nat (bneed P0) in
  Forall (le 2%nat) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> mk6 *> [S0]^^h *> rr ->
  (b + 12 * q <= g)%nat -> ((g - b) mod 4 = 1)%nat ->
  let I := V - Z.of_nat (g - b) in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * q + 28 <= h)%nat ->
  let need := 4 * I + 12 * Z.of_nat p + 68 in
  need + Z.of_nat (lin3e58_hand.hcost q) <= Z.of_nat h ->
  16 * FF (2 * p + 4) <= Z.of_nat g + 1 ->
  ClE (S m) l + Z.of_nat g + Z.of_nat h + 4 <= tAzE l + 178 * aL (S (S m)) + 12 * Z.of_nat p + 120 ->
  let Lam := LamE (S m) l g I in
  LandOK q Lam ->
  Lam mod 4 = 0 /\ 4 <= Lam /\
  exists s' np, (1 <= s' <= 2 * Lp q)%nat /\ UO q t1 s' = Lam /\ UO q t1 (s' - 1) = Lam - 4 /\ NF (blkS q s') /\
    Z.of_nat np = tAzE l - 3 * Z.of_nat s' /\
    lin3w_wipe.CHr (resN (LE l Fb) [(na, Wa)]) Ktop W0 r0 -[tm]->+
    lin3e50_sweep.rden (FO (q - 1) t1, 2 * LpN (q - 1) - 3, 2)%N (ls (Lpin m) (Kpar q s' ++ [O; np]))
      ([S0]^^(Z.to_nat (Z.of_nat h - need) - lin3e58_hand.hcost q) *> rr).
Proof.
  intros Em HFin l p P0 nn Fb rhoa na Wa G1 F2 V q b HK HW Hrs Hg Hg4 I H1 H2 Hh need Hroom HFF HL4 Lam HLand.
  destruct (even_S m Em) as [He Hm]. pose proof (memo_seq_closed m) as HR. fold l in HR.
  pose proof (FbStop_real m Fb1 Em) as HF. fold l Fb in HF.
  assert (HI0 : 0 <= I) by lia.
  assert (Hb : need <= Z.of_nat h) by lia.
  pose proof (zc_even (S m) l Fb Ktop W0 r0 g h rr Hm He HR HF) as ZC. cbv zeta in ZC.
  rewrite (need_even (S m) l Hm He HR Fb HF) in ZC.
  rewrite (zcgen_even (S m) l Hm He HR Fb HF g) in ZC.
  destruct (ZC HK HW Hrs Hg Hg4 H1 H2 Hh Hb) as [Z0' R1'].
  assert (EZc : KspE (S m) l + 3 * Z.of_N (GK (S m + 2) (kOf l)) + 16 * Z.of_nat (lp l) + 44 + Z.of_nat g + need = ZcE (S m) l g I)
    by (unfold ZcE, ClE, need, p; lia).
  assert (Z0 : 0 <= ZcE (S m) l g I) by (rewrite <- EZc; exact Z0').
  assert (R1 : lin3w_wipe.CHr (resN (LE l Fb) [(na, Wa)]) Ktop W0 r0 -[tm]->+
     lin3w_wipe.CHr (LbotE l Fb) [] (repeat Tp (Z.to_nat (ZcE (S m) l g I))) (fzB q ([S1] *> [S0]^^(Z.to_nat (Z.of_nat h - need)) *> rr)))
    by (rewrite <- EZc; exact R1').
  clear ZC Z0' R1'.
  assert (HgB : (N.to_nat (bneed (P0K (S m + 2))) <= g)%nat) by (fold P0 b; lia).
  pose proof (g_mod4 (S m) l Hm He HR Fb HF g HgB Hg4) as Hg1.
  pose proof (lamE_mod4 (S m) l Hm He HR Fb HF g I Hg1) as HM. fold Lam in HM.
  pose proof (lamE_ge4 (S m) l Hm He HR Fb HF g I h ltac:(fold p need; lia) ltac:(fold p; lia)) as HG4. fold Lam in HG4.
  split; [exact HM|]. split; [exact HG4|].
  assert (EZN : Z.of_N (Z.to_N (ZcE (S m) l g I)) = ZcE (S m) l g I) by lia.
  pose proof (LamOf_E m g I _ Em EZN) as ELam. fold l Lam in ELam.
  pose proof (qL_val m) as Eq. fold l p q in Eq.
  destruct (frozen_to_sweep m (Z.to_N (ZcE (S m) l g I)) (Z.to_nat (Z.of_nat h - need)) rr Em HFin) as (s' & np & Hs & E1 & E2 & HNF & Enp & R2).
  - fold l p. rewrite EZN. apply (zcE_F (S m) l Hm He HR Fb HF g I HI0 HFF).
  - rewrite ELam. exact HM.
  - rewrite ELam. exact HG4.
  - rewrite ELam, Eq. exact HLand.
  - rewrite Eq. lia.
  - rewrite ELam, Eq in *. exists s', np. split; [exact Hs|]. split; [exact E1|]. split; [exact E2|]. split; [exact HNF|].
    split; [rewrite Enp, (tAS_oddm m Em); reflexivity|].
    eapply progress_trans; [exact R1|]. pose proof (leftE m Fb Em) as EL. fold l in EL. rewrite EL. rewrite Z_N_nat in R2. exact R2.
Qed.

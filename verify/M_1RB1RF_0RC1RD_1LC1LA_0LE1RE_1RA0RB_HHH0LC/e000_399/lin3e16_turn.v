From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d25_comp lin3d27_death lin3m3_child lin3s3_fdesc lin3w_episodes lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3m2_ahalf lin3r13_psi lin3r19_jump lin3e9_unit lin3e13_turn lin3e13_cycle lin3e16_child.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Theorem e16_turn P0 Wa rhoa na Wb (rho gbc : N) nb ct P1 (sf : N) uf (inc : N) cEc lb K0 Ktop W0 r0 G2 g Z :
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rnd Wa = (blk (S P0) rhoa, false, true) -> rnd Wb = (blk (S P0) (N.to_nat rho), false, true) ->
  (rhoa < Lp (S P0))%nat -> N.to_nat gbc = (3 * rhoa + na + 2)%nat ->
  lin3m3_child.childChk P0 rho gbc ct = Some (P1, sf, uf, inc, cEc) -> (sf <= 2 * LpN P1)%N ->
  let U := (lin3d25_comp.Uout P0 + lin3d27_death.Kd P0 + Z.of_nat uf)%Z in
  (U <= Z.of_nat G2)%Z -> Z.of_nat g = (Z.of_nat G2 - U)%Z ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + cOv (S P0) + (cEc + G2))) *> Z ->
  P1 = (2 * P0 + 3)%nat /\
  (15 * psi (FO P1 tE) sf =
     22 * FF P0 ^ 2 - 120 * (Z.of_nat P0 + 3) * (FF P0 + 1) - 127
     - 30 * FF P0 * (psi (FE (S P0) tE) rho - Z.of_N gbc) - 15 * (Z.of_nat uf - 4))%Z /\
  (3 * (Z.of_N inc + cO P1 sf) =
     3 * cE (S P0) rho + 3 * Z.of_N gbc + 2 * FF P0 + 12 * Z.of_nat P0 + 43 + 3 * Z.of_nat uf)%Z /\
  lin3w_wipe.CHr (resL (resL (ls lb K0) nb Wb) na Wa) Ktop W0 r0 -[tm]->+
  cfgR (ls lb K0) (N.to_nat inc + (3 + nb)) (enc (phiO P1 (N.to_nat sf))) (tc t1 *> [S0]^^g *> Z).
Proof.
  intros HK HW Ha Hb Hr Eg HC Hsf U HU Hg HZ.
  destruct (child_value _ _ _ _ _ _ _ _ _ HC Hsf) as (E1 & E2 & E3).
  split; [exact E1|]. split; [exact E2|]. split; [exact E3|].
  exact (e13_turn_chk P0 Wa rhoa na Wb rho gbc nb ct P1 sf uf inc cEc lb K0 Ktop W0 r0 G2 g Z HK HW Ha Hb Hr Eg HC HU Hg HZ).
Qed.
Lemma psi_t1 q s : psi (FO q t1) s = (psi (FO q tE) s - 1)%Z.
Proof. unfold psi, cellsFN. cbn [phiFN fst snd tlen tc length]. lia. Qed.
Lemma bOf_psi q s : (s <= 2 * LpN q)%N ->
  Z.of_N (bOf q s) = (psi (FO q tE) s - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q))%Z.
Proof.
  intro Hs. unfold bOf. pose proof (used_psi (FO q t1) s s (or_intror eq_refl) Hs ltac:(lia)) as E.
  rewrite N.sub_diag, !psi_t1 in E. lia.
Qed.
Lemma usedF_psi Pb rho : (rho < Lp Pb)%nat ->
  Z.of_nat (usedF (FE Pb tE) rho rho) = (psi (FE Pb tE) (N.of_nat rho) - psi (FE Pb tE) 0)%Z.
Proof.
  intro Hr. pose proof (used_psi (FE Pb tE) (N.of_nat rho) (N.of_nat rho) (or_introl eq_refl)
                          ltac:(cbn [maxSN]; rewrite LpN_eq; lia) ltac:(lia)) as E.
  rewrite usedFN_eq, N.sub_diag, nat_N_Z in E. exact E.
Qed.
Section Reservoir.
Variables (P0 h : nat) (c : Z).
Variables (c1 kp kc : Z).
Variable cEc : nat.
Let Pb := S P0.
Let P := (2 * P0 + 2)%nat.
Local Open Scope Z_scope.
Definition Chunk (W : list ps) (rho n : nat) : Prop :=
  rnd W = (blk Pb rho, false, true) /\ (rho < Lp Pb)%nat /\
  2 * Z.of_nat n = 3 * Z.of_nat rho - kp /\ cE Pb (N.of_nat rho) = kc.
Let F := FF P0.
Definition CD15 : Z := 22 * F ^ 2 - 120 * (Z.of_nat P0 + 3) * (F + 1) - 127.
Definition PO30 (x : Z) : Z := 2 * CD15 - 30 * F * (87 * x + 6 * c1 - 2 * kc + kp - 4).
Definition L30 (x : Z) : Z := PO30 x + 30 * kc + 855 * x + 45 * c1 - 30 * kp + 20 * F + 120 * Z.of_nat P0 + 700.
Definition U16 : Z := lin3d25_comp.Uout P0 + lin3d27_death.Kd P0 + 4.
Definition KK : Z := Z.of_nat (cOv Pb) + Z.of_nat cEc + U16 + Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1) + Z.of_nat (cQ (S P)).
Definition R30 (x0 : Z) : Z :=
  L30 x0 - 90 * (256 * x0 + 17 * c1) + 30 * kc + 30 * psi (FE Pb tE) 0 - 30 * KK - PO30 (256 * x0 + 17 * c1)
  + 30 * psi (FO (S P) tE) 0.
Lemma R30_aff x0 : R30 x0 = R30 0 + 22185 * (30 * F - 1) * x0.
Proof. unfold R30, L30, PO30. ring. Qed.
Theorem arrival30 Wa rhoa na Wb rhob nb ct P1 sf inc :
  Chunk Wa rhoa na -> Chunk Wb rhob nb -> Z.of_nat rhob = 16 * Z.of_nat rhoa + c1 ->
  lin3m3_child.childChk P0 (N.of_nat rhob) (N.of_nat (3 * rhoa + na + 2)) ct = Some (P1, sf, 4%nat, inc, cEc) ->
  (sf <= 2 * LpN P1)%N ->
  P1 = S P /\ 30 * psi (FO (S P) tE) sf = PO30 (Z.of_nat rhoa) /\
  30 * (3 * Z.of_N sf + Z.of_N inc + 3 + Z.of_nat nb) = L30 (Z.of_nat rhoa).
Proof.
  intros (_ & _ & Hna & _) (_ & _ & Hnb & Hcb) Hrb HC Hsf.
  destruct (child_value _ _ _ _ _ _ _ _ _ HC Hsf) as (E1 & E2 & E3).
  assert (EP : P1 = S P) by (unfold P; lia). clear E1. subst P1. split; [reflexivity|].
  change (Z.of_nat 4) with 4 in E2, E3.
  assert (EpE : psi (FE (S P0) tE) (N.of_nat rhob) = 3 * Z.of_nat rhob - kc).
  { rewrite psiE_cells. fold Pb. rewrite Hcb. lia. }
  assert (Egb : Z.of_N (N.of_nat (3 * rhoa + na + 2)) = 3 * Z.of_nat rhoa + Z.of_nat na + 2) by lia.
  fold Pb in E3. rewrite Hcb in E3.
  remember (psi (FE (S P0) tE) (N.of_nat rhob)) as pE. remember (Z.of_N (N.of_nat (3 * rhoa + na + 2))) as gb.
  set (pO := psi (FO (S P) tE) sf) in *.
  assert (E : 2 * (pE - gb) = 87 * Z.of_nat rhoa + 6 * c1 - 2 * kc + kp - 4) by lia.
  assert (EO : 30 * pO = PO30 (Z.of_nat rhoa)).
  { unfold PO30, CD15. rewrite <- E. replace (30 * pO) with (2 * (15 * pO)) by ring. rewrite E2. unfold F. ring. }
  split; [exact EO|].
  pose proof (psiO_cells (S P) sf) as EC. fold pO in EC. unfold L30. rewrite <- EO. unfold F. lia.
Qed.
Theorem r0_30 x0 rhoa sf (X0 gz : Z) : Z.of_nat rhoa = 256 * x0 + 17 * c1 ->
  (rhoa < Lp Pb)%nat -> cE Pb (N.of_nat rhoa) = kc ->
  30 * (X0 - 6) = L30 x0 -> 30 * psi (FO (S P) tE) sf = PO30 (Z.of_nat rhoa) -> (sf <= 2 * LpN (S P))%N ->
  gz = X0 - 2 - 4 - Z.of_nat (usedF (FE Pb tE) rhoa rhoa) - Z.of_nat (cOv Pb) - Z.of_nat cEc - U16 ->
  30 * (gz - Z.of_N (bOf (S P) sf)) = R30 x0.
Proof.
  intros Hx Hr Hc HX HO Hsf ->. rewrite (bOf_psi _ _ Hsf), (usedF_psi _ _ Hr), psiE_cells, Hc, nat_N_Z.
  unfold R30, KK. rewrite <- Hx, <- HO, <- HX. ring.
Qed.
End Reservoir.

(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d25_to_s5_absorb e0_to_e0_fastphi r2_to_r6_sym r_to_t_count b2_to_d1_level2.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3r13_psi.
Import lin3b1_jump.
Definition psi (F : fam) (s : N) : Z := (3 * Z.of_N s - Z.of_nat (cellsFN F s))%Z.
End lin3r13_psi.

Module lin3r19_jump.
Import lin3b1_jump lin3r13_psi.
Lemma cells_round_le F s k : famOK F -> (s <= maxSN F)%N -> (k <= s)%N ->
  (N.of_nat (cellsFN F s) <= 3 * k + N.of_nat (cellsFN F (s - k)))%N.
Proof.
  intros HF Hs Hk.
  rewrite <- (N2Nat.id s), <- (N2Nat.id k) in *. rewrite <- Nat2N.inj_sub, !cellsFN_eq.
  rewrite maxSN_eq in Hs.
  pose proof (usedF_eq F (N.to_nat s) (N.to_nat k) HF ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem psi_mono F s k : famOK F -> (s <= maxSN F)%N -> (k <= s)%N -> (psi F (s - k) <= psi F s)%Z.
Proof.
  intros HF Hs Hk. pose proof (cells_round_le F s k HF Hs Hk) as H. unfold psi.
  rewrite N2Z.inj_sub by exact Hk. apply N2Z.inj_le in H. rewrite N2Z.inj_add, N2Z.inj_mul, nat_N_Z in H.
  rewrite nat_N_Z in H. lia.
Qed.
Theorem used_psi F s k : famOK F -> (s <= maxSN F)%N -> (k <= s)%N ->
  Z.of_N (usedFN F s k) = (psi F s - psi F (s - k))%Z.
Proof.
  intros HF Hs Hk. pose proof (cells_round_le F s k HF Hs Hk) as H. unfold usedFN, psi.
  rewrite N2Z.inj_sub by exact H. rewrite N2Z.inj_add, N2Z.inj_mul, !nat_N_Z, N2Z.inj_sub by exact Hk. lia.
Qed.
End lin3r19_jump.

Module lin3r20_round.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3d14_kappa.
Local Open Scope N_scope.
Definition gB (P : nat) (rho : N) : N := cellsW (blkN P rho).
Definition levF (F : fam) : nat := match F with Fam _ P _ => P end.
Definition baseF (F : fam) : N :=
  match F with Fam o P en =>
    6 * N.of_nat P + (match en with Some T => 8 + N.of_nat (tlen T) | None => 4 end) + (if o then 3 else 0) end.
Definition isOdd (F : fam) : bool := match F with Fam o _ _ => o end.
Definition hdF (F : fam) (s : N) : N :=
  if isOdd F then (if s =? 0 then 2 else if s <=? LpN (levF F) then 1 else 0) else 0.
Definition rrF (F : fam) (s : N) : N :=
  if isOdd F then (if s =? 0 then LpN (levF F) - 1 else if s <=? LpN (levF F) then s - 1 else s - LpN (levF F) - 1)
  else s.
Lemma tlen_tailOf x : (phi_ x + tlen (tailOf (plo x)))%nat = (N.to_nat (ccl x) + 2)%nat.
Proof. destruct x; reflexivity. Qed.
Lemma vbody_cells H w : w <> [] ->
  N.of_nat (rl (enc (vbody H w)) + tlen (vtail w)) =
  4 + N.of_nat (dsum H) + 3 * N.of_nat (length H) + 6 * N.of_nat (length w) + cellsW w.
Proof.
  intro Hw. destruct (exists_last Hw) as [u [x Ex]]. subst w.
  unfold vbody, vtail. rewrite removelast_last, last_last, rl_enc.
  cbn [dsum length]. rewrite !lin3d14_kappa.dsum_app, !length_app, lin3d14_kappa.dg_len'. cbn [dsum length].
  rewrite cellsW_app. cbn [cellsW length].
  pose proof (dsum_dg u) as E. pose proof (tlen_tailOf x) as E2.
  lia.
Qed.
Lemma blk_ne P rho : (1 <= P)%nat -> blkN P rho <> [].
Proof. intros HP E. pose proof (blkN_length P rho) as L. rewrite E in L. cbn in L. lia. Qed.
Theorem cells_fam F s : famOK F ->
  N.of_nat (cellsFN F s) = baseF F + hdF F s + gB (levF F) (rrF F s).
Proof.
  intros HF. unfold cellsFN, gB. destruct F as [[] P [T|]]; cbn [phiFN fst snd baseF hdF rrF isOdd levF];
    unfold phiEN, phiON, phiVEN, phiVON, phiVO_hwN, oddhw.
  1, 2: destruct (N.eqb_spec s 0); [|destruct (N.leb_spec s (LpN P))].
  all: cbn [fst snd app].
  4-6, 8: rewrite vbody_cells by exact (blk_ne P _ HF); rewrite blkN_length; cbn [dsum length]; lia.
  all: rewrite rl_enc; cbn [dsum length]; rewrite lin3d14_kappa.dsum_app, length_app, lin3d14_kappa.dg_len', blkN_length;
    cbn [dsum length]; rewrite !Nat2N.inj_add, !Nat2N.inj_mul, dsum_dg; lia.
Qed.
Definition offF (F : fam) (s : N) : Z := (Z.of_N s - Z.of_N (rrF F s))%Z.
Fixpoint lastP (w : list ps) : ps := match w with [] => pBp | [x] => x | _ :: v => lastP v end.
Lemma lastP_cons x v : v <> [] -> lastP (x :: v) = lastP v.
Proof. destruct v; [congruence|reflexivity]. Qed.
End lin3r20_round.

Module lin3r20_jumpc.
Import lin3b1_jump lin3s7_blk lin3r20_round.
Local Open Scope N_scope.
Lemma tdg_pairOf d : d < 4 -> tdg (pairOf d) = d.
Proof. intro H. unfold pairOf. destruct (N.eqb_spec d 0); [subst; reflexivity|].
  destruct (N.eqb_spec d 1); [subst; reflexivity|]. destruct (N.eqb_spec d 2); [subst; reflexivity|].
  cbn. lia. Qed.
Theorem Tv_lowW T h : Tv (lowW T h) + T mod 4 = T mod 4 ^ N.of_nat (S h).
Proof.
  induction h as [|h IH].
  - cbn [lowW Tv]. rewrite N.add_0_l. cbn. reflexivity.
  - cbn [lowW Tv]. rewrite lowW_length.
    rewrite tdg_pairOf by (apply N.mod_lt; lia).
    rewrite <- N.add_assoc, IH.
    rewrite (pow4_S (S h)).
    rewrite (N.mul_comm 4 (4 ^ N.of_nat (S h))), N.Div0.mod_mul_r. lia.
Qed.
Lemma NF_lowW T h : NF (lowW T h).
Proof.
  induction h as [|h IH]; [constructor|]. cbn [lowW]. constructor; [|exact IH].
  unfold pairOf. repeat match goal with |- context [N.eqb ?a ?b] => destruct (N.eqb a b) end; reflexivity.
Qed.
Lemma lastP_app u x : lastP (u ++ [x]) = x.
Proof. induction u as [|z u IH]; [reflexivity|]. cbn [app]. rewrite lastP_cons; [exact IH|]. destruct u; discriminate. Qed.
Lemma last_split w : w <> [] -> w = removelast w ++ [lastP w].
Proof.
  intro H. destruct (exists_last H) as [u [x ->]]. rewrite removelast_last, lastP_app. reflexivity.
Qed.
Lemma nfrz_NF w : NF w -> nfrz w = 0.
Proof. induction 1 as [|x w Hx _ IH]; [reflexivity|]. cbn [nfrz]. rewrite Hx, IH. reflexivity. Qed.
Definition offR (F : fam) (h : N) : N := if isOdd F then (if h =? 1 then 1 else LpN (levF F) + 1) else 0.
Definition Kc (F : fam) (h : N) : Z :=
  (3 * Z.of_N (offR F h) - Z.of_N (baseF F) - Z.of_N h + 2 * Z.of_nat (levF F))%Z.
End lin3r20_jumpc.

Module lin3e9_unit.
Import lin3t_round lin3k_phi lin3b1_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3r13_psi.
Local Open Scope N_scope.
Definition regN (hb : bool) : N := if hb then 0 else 1.
Definition stOf (P : nat) (hb : bool) (rho : N) : N := rho + offR (FO P t1) (regN hb).
Definition hdd (hb : bool) : nat := if hb then 0%nat else 1%nat.
Lemma stOf_max P hb rho : rho < LpN P -> stOf P hb rho <= 2 * LpN P.
Proof. intro H. unfold stOf, offR. destruct hb; cbn [isOdd levF regN N.eqb Pos.eqb]; lia. Qed.
Lemma stOf_phi P hb rho : rho < LpN P ->
  fst (phiFN (FO P t1) (stOf P hb rho)) = (2 :: hdd hb :: dg (blkN P rho) ++ [0])%nat.
Proof.
  intros Hr. cbn [phiFN fst]. unfold stOf, offR. cbn [isOdd levF].
  destruct hb; cbn [regN hdd N.eqb Pos.eqb].
  - rewrite N.add_assoc. exact (lin3s7_cells.phiON_sOf P false rho Hr).
  - exact (lin3s7_cells.phiON_sOf P true rho Hr).
Qed.
Definition scN (P : nat) : N := 2 * LpN P - 2.
Definition psiC (P : nat) : Z := psi (FO P t1) (scN P).
Definition AP (P : nat) : Z := (psiC P - Kc (FO P t1) 1)%Z.
Definition cQ (q : nat) : nat :=
  match roundT (enc (lin3e1b_fastphi2.phiONW2 (q - 1) (2 * lin3b1_jump.LpN (q - 1) - 1))) t1 with Some (_, _, c) => c | None => 0%nat end.
Definition bOf (q : nat) (s : N) : N := usedFN (FO q t1) s s + N.of_nat (cQ q).
Definition KU (P : nat) : Z := (3 * AP P + 3 * Z.of_N (scN P) + 32)%Z.
Definition KR (P : nat) : Z :=
  (4 * AP P + 24 + Kc (FO (S P) t1) 1 - psi (FO (S P) t1) 0 + Z.of_nat (cQ (S P)))%Z.
Definition RloN (P : nat) : N := 9 * N.of_nat P + 109.
Lemma LpN_ge5 P : (1 <= P)%nat -> 5 <= LpN P.
Proof. destruct P as [|P]; [lia|]. intros _. rewrite LpN_S. pose proof (LpN_pos P). lia. Qed.
Lemma Kc_reg P : (Kc (FO P t1) 0 = Kc (FO P t1) 1 + Z.of_N (4 ^ N.of_nat (S P)))%Z.
Proof. unfold Kc, offR. cbn [isOdd levF baseF N.eqb Pos.eqb]. rewrite lin3z04_blk.pow_L. lia. Qed.
Lemma phiFN_O P s : fst (phiFN (FO P t1) s) = phiO P (N.to_nat s) /\ snd (phiFN (FO P t1) s) = t1.
Proof. split; [symmetry; apply lin3d31_orbit.phiO_N|reflexivity]. Qed.
End lin3e9_unit.

Module lin3e16_pi.
Local Open Scope Z_scope.
Export lin3d14_kappa (dig, pw, cntZ, qf_pw, pos, pw_snd, q3_pos, q3_snd, pow_m2_inj, tE1, iterC_pos).
End lin3e16_pi.

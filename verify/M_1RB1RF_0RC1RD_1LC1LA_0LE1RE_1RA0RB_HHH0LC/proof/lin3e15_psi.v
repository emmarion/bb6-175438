From L3 Require Import c0_to_c0_closure d31_to_e16_pi d40_to_r20_jumpc.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3b1_jump lin3s7_blk lin3e9_unit.
Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_round lin3r20_jumpc lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Fixpoint fex (w : list ps) : N :=
  match w with [] => 0 | x :: v => (if nfz x then 0 else LpN (length v) - 1) + fex v end.
Definition idx (w : list ps) : N := valW w - fex w.
Ltac ncs := repeat match goal with
  | |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b); try lia
  | |- context [N.leb ?a ?b] => destruct (N.leb_spec a b); try lia
  end.
Theorem valW_blkN P : forall rho, rho < LpN P -> valW (blkN P rho) = rho + fex (blkN P rho).
Proof.
  induction P as [|m IH]; intros rho Hr; [cbn in *; lia|].
  rewrite LpN_S in Hr. pose proof (LpN_pos m) as Hl.
  pose proof (lin3e0_fastphi.blkN_x m rho) as E. cbv zeta in E. rewrite E. clear E.
  destruct (N.eqb_spec rho 0) as [E0|E0].
  { cbn [valW fex nfz offp]. try rewrite blkN_length; rewrite (IH (LpN m - 1)) by lia. lia. }
  destruct (N.leb_spec rho (LpN m)).
  { cbn [valW fex nfz offp]. try rewrite blkN_length; rewrite (IH (rho - 1)) by lia. lia. }
  destruct (N.leb_spec rho (2 * LpN m)).
  { cbn [valW fex nfz offp]. try rewrite blkN_length; rewrite (IH (rho - LpN m - 1)) by lia. lia. }
  destruct (N.eqb_spec rho (2 * LpN m + 1)).
  { cbn [valW fex nfz offp]. try rewrite blkN_length; rewrite (IH (LpN m - 1)) by lia. lia. }
  destruct (N.leb_spec rho (3 * LpN m + 1)).
  { cbn [valW fex nfz offp]. try rewrite blkN_length; rewrite (IH (rho - 2 * LpN m - 2)) by lia. lia. }
  cbn [valW fex nfz offp]. try rewrite blkN_length; rewrite (IH (rho - 3 * LpN m - 2)) by lia. lia.
Qed.
Corollary idx_blkN P rho : rho < LpN P -> idx (blkN P rho) = rho.
Proof. intro H. unfold idx. rewrite (valW_blkN P rho H). lia. Qed.
Fixpoint okG (w : list ps) : Prop :=
  match w with
  | [] => True
  | x :: v => okG v /\ match x with
                       | pDp | pBp => idx v + 1 = LpN (length v)
                       | pA => idx v + 2 <= LpN (length v)
                       | _ => True
                       end
  end.
Theorem okG_blk w : okG w -> fex w <= valW w /\ idx w < LpN (length w) /\ blkN (length w) (idx w) = w.
Proof.
  induction w as [|x v IH]; cbn [okG]; intro H.
  - cbn. split; [lia|]. split; [lia|reflexivity].
  - destruct H as [Hv Hx]. destruct (IH Hv) as (Hf & Hlt & Hb).
    set (m := length v) in *. pose proof (LpN_pos m) as Hl.
    assert (Ei : idx (x :: v) = offp x (LpN m) + idx v - (if nfz x then 0 else LpN m - 1)).
    { unfold idx in *. cbn [valW fex]. fold m. lia. }
    assert (Ef : fex (x :: v) <= valW (x :: v)).
    { cbn [valW fex]. fold m. unfold idx in *. destruct x; cbn [nfz offp]; lia. }
    split; [exact Ef|]. cbn [length]. fold m. rewrite LpN_S.
    pose proof (lin3e0_fastphi.blkN_x m (idx (x :: v))) as E. cbv zeta in E. rewrite E. clear E.
    rewrite Ei. clear Ei Ef.
    destruct x; cbn [offp nfz] in *.
    + split; [lia|]. ncs. f_equal. transitivity (blkN m (idx v)); [f_equal; lia|exact Hb].
    + split; [lia|]. ncs. f_equal. transitivity (blkN m (idx v)); [f_equal; lia|exact Hb].
    + split; [lia|]. ncs. f_equal. transitivity (blkN m (idx v)); [f_equal; lia|exact Hb].
    + split; [lia|]. ncs. f_equal. transitivity (blkN m (idx v)); [f_equal; lia|exact Hb].
    + split; [lia|]. ncs. f_equal. transitivity (blkN m (idx v)); [f_equal; lia|exact Hb].
    + split; [lia|]. ncs. f_equal. transitivity (blkN m (idx v)); [f_equal; lia|exact Hb].
Qed.
Theorem blk_okG P : forall rho, rho < LpN P -> okG (blkN P rho).
Proof.
  induction P as [|m IH]; intros rho Hr; [exact I|].
  rewrite LpN_S in Hr. pose proof (LpN_pos m) as Hl.
  pose proof (lin3e0_fastphi.blkN_x m rho) as E. cbv zeta in E. rewrite E. clear E.
  destruct (N.eqb_spec rho 0) as [E0|E0].
  { cbn [okG]. split; [apply IH; lia|]. rewrite blkN_length, idx_blkN by lia. lia. }
  destruct (N.leb_spec rho (LpN m)).
  { cbn [okG]. split; [apply IH; lia|exact I]. }
  destruct (N.leb_spec rho (2 * LpN m)).
  { cbn [okG]. split; [apply IH; lia|exact I]. }
  destruct (N.eqb_spec rho (2 * LpN m + 1)).
  { cbn [okG]. split; [apply IH; lia|]. rewrite blkN_length, idx_blkN by lia. lia. }
  destruct (N.leb_spec rho (3 * LpN m + 1)).
  { cbn [okG]. split; [apply IH; lia|exact I]. }
  cbn [okG]. split; [apply IH; lia|]. rewrite blkN_length, idx_blkN by lia. lia.
Qed.
Lemma fex_okW w : okW w -> fex w = 0.
Proof.
  induction w as [|x v IH]; [reflexivity|]. cbn [okW fex]. intros [Hv Hx]. rewrite (IH Hv).
  destruct x; cbn [nfz]; try reflexivity; subst v; reflexivity.
Qed.
Lemma idx_okW w : okW w -> idx w = valW w.
Proof. intro H. unfold idx. rewrite (fex_okW w H). lia. Qed.
Theorem okW_okG w : okW w -> okG w.
Proof.
  induction w as [|x v IH]; [exact (fun _ => I)|]. cbn [okW okG]. intros [Hv Hx]. split; [exact (IH Hv)|].
  rewrite (idx_okW v Hv). destruct x; try exact I; try exact Hx; subst v; reflexivity.
Qed.
Lemma fex_app u v : NF u -> fex (u ++ v) = fex v.
Proof. induction 1 as [|x u Hx _ IH]; [reflexivity|]. cbn [app fex]. rewrite Hx, IH. lia. Qed.
Lemma nfrz_app u v : nfrz (u ++ v) = nfrz u + nfrz v.
Proof. induction u as [|x u IH]; [reflexivity|]. cbn [app nfrz]. rewrite IH. lia. Qed.
Lemma valW_app_ge u v : valW v <= valW (u ++ v).
Proof. induction u as [|x u IH]; [cbn; lia|]. cbn [app valW]. lia. Qed.
Lemma idx_app_ge u v : NF u -> idx v <= idx (u ++ v).
Proof. intro H. unfold idx. rewrite (fex_app u v H). pose proof (valW_app_ge u v). lia. Qed.
Lemma cellsW_app' u v : cellsW (u ++ v) = cellsW u + cellsW v.
Proof. induction u as [|x u IH]; [reflexivity|]. cbn [app cellsW]. rewrite IH. lia. Qed.
Definition Ev (w : list ps) : Z := (Z.of_N (Tv w) - 4 * Z.of_N (nfrz w) - 3 * Z.of_N (fex w))%Z.
Lemma Ev_app u v : NF u -> Ev (u ++ v) = (4 ^ Z.of_nat (length v) * Z.of_N (Tv u) + Ev v)%Z.
Proof.
  intro H. unfold Ev. rewrite Tv_app, nfrz_app, (nfrz_NF u H), (fex_app u v H).
  rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. cbn [N.add]. lia.
Qed.
Theorem idx3 w : fex w <= valW w -> (3 * Z.of_N (idx w) = Ev w + Z.of_N (cellsW w) + 2 * Z.of_nat (length w))%Z.
Proof.
  intro H. unfold idx, Ev. pose proof (T_rel w) as ET. pose proof (cellsW_sD w) as EC.
  apply (f_equal Z.of_N) in ET. apply (f_equal Z.of_N) in EC.
  rewrite !N2Z.inj_add, !N2Z.inj_mul in ET, EC. rewrite nat_N_Z in EC. rewrite N2Z.inj_sub by exact H. lia.
Qed.
Theorem psi_fam_G F s : famOK F -> s <= maxSN F -> rrF F s < LpN (levF F) ->
  psi F s = (Ev (blkN (levF F) (rrF F s)) + 3 * offF F s - Z.of_N (baseF F) - Z.of_N (hdF F s) + 2 * Z.of_nat (levF F))%Z.
Proof.
  intros HF Hs Hr. unfold psi, offF. rewrite <- nat_N_Z, cells_fam by assumption. unfold gB.
  set (w := blkN (levF F) (rrF F s)).
  pose proof (valW_blkN _ _ Hr) as Hv. fold w in Hv.
  assert (Hle : fex w <= valW w) by lia.
  assert (Lw : length w = levF F) by apply blkN_length.
  pose proof (idx3 w Hle) as E3. unfold idx in E3. rewrite Lw in E3.
  rewrite N2Z.inj_sub in E3 by exact Hle. rewrite !N2Z.inj_add. lia.
Qed.
Theorem stOf_psi_G P hb w : okG w -> length w = P -> 1 <= idx w ->
  psi (FO P t1) (stOf P hb (idx w)) = (Ev w + Kc (FO P t1) (regN hb))%Z.
Proof.
  intros Hok Hl H1. destruct (okG_blk w Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  destruct (stOf_spec P hb (idx w) Hlt H1) as (Hh & Hrr & Hoff & Hm).
  pose proof (psi_fam_G (FO P t1) (stOf P hb (idx w)) (or_intror eq_refl)) as E. cbn [maxSN levF] in E.
  rewrite Hrr in E. rewrite Hb in E. specialize (E Hm Hlt).
  rewrite E, Hoff, Hh. unfold Kc. cbn [levF]. lia.
Qed.

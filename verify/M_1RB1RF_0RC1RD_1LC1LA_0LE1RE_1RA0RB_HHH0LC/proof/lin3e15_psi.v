From L3 Require Import d25_to_s5_absorb e0_to_e0_fastphi e9_to_e16_pi r_to_t_count.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3b1_jump lin3s7_blk.
Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_round lin3r20_jumpc lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma nfrz_app u v : nfrz (u ++ v) = nfrz u + nfrz v.
Proof. induction u as [|x u IH]; [reflexivity|]. cbn [app nfrz]. rewrite IH. lia. Qed.
Lemma idx_app_ge u v : NF u -> idx v <= idx (u ++ v).
Proof. intro H. unfold idx. rewrite (fex_app u v H). pose proof (valW_app_ge u v). lia. Qed.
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

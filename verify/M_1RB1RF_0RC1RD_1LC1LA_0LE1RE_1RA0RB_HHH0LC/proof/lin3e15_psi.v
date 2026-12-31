From L3 Require Import e0_to_e0_fastphi d25_to_s5_absorb e9_to_e16_pi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3b1_jump lin3s7_blk.
Export lin3c1_entry(Ew, edg).
Import lin3b1_jump lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_round lin3r20_jumpc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Local Open Scope N_scope.
(* The value of a word from its base-four number and its frozen marks. *)
Theorem Ew_marks w : Ew w = (Z.of_N (Tv w) - 4 * Z.of_N (nfrz w) - 3 * Z.of_N (fex w))%Z.
Proof.
  induction w as [|x v IH]; [reflexivity|].
  cbn [Tv nfrz fex Ew]. rewrite IH.
  pose proof (lin3z04_blk.pow_L (length v)) as EL. apply (f_equal Z.of_N) in EL.
  pose proof (LpN_pos (length v)) as HL.
  destruct x; cbn [nfz tdg edg]; rewrite ?N2Z.inj_sub by lia; lia.
Qed.
Lemma Ew_free u v : NF u -> Ew (u ++ v) = (4 ^ Z.of_nat (length v) * Z.of_N (Tv u) + Ew v)%Z.
Proof.
  intro H. rewrite !Ew_marks. rewrite Tv_app, nfrz_app, (nfrz_NF u H), (fex_app u v H).
  rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. cbn [N.add]. lia.
Qed.
Lemma Ew_plain w : NF w -> Ew w = Z.of_N (Tv w).
Proof. intro H. pose proof (Ew_free w [] H) as E. rewrite app_nil_r in E. rewrite E. cbn [length Ew]. lia. Qed.
Theorem idx3 w : fex w <= valW w -> (3 * Z.of_N (idx w) = Ew w + Z.of_N (cellsW w) + 2 * Z.of_nat (length w))%Z.
Proof.
  intro H. unfold idx. rewrite Ew_marks. pose proof (T_rel w) as ET. pose proof (cellsW_sD w) as EC.
  apply (f_equal Z.of_N) in ET. apply (f_equal Z.of_N) in EC.
  rewrite !N2Z.inj_add, !N2Z.inj_mul in ET, EC. rewrite nat_N_Z in EC. rewrite N2Z.inj_sub by exact H. lia.
Qed.
Theorem psi_fam_G F s : famOK F -> s <= maxSN F -> rrF F s < LpN (levF F) ->
  psi F s = (Ew (blkN (levF F) (rrF F s)) + 3 * offF F s - Z.of_N (baseF F) - Z.of_N (hdF F s) + 2 * Z.of_nat (levF F))%Z.
Proof.
  intros HF Hs Hr. unfold psi, offF. rewrite <- nat_N_Z, cells_fam by assumption. unfold gB.
  set (w := blkN (levF F) (rrF F s)).
  pose proof (valW_blkN _ _ Hr) as Hv. fold w in Hv.
  assert (Hle : fex w <= valW w) by lia.
  assert (Lw : length w = levF F) by apply blkN_length.
  pose proof (idx3 w Hle) as E3. unfold idx in E3. rewrite Lw in E3.
  rewrite N2Z.inj_sub in E3 by exact Hle. rewrite !N2Z.inj_add. lia.
Qed.

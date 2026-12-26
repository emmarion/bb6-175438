From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3r13_psi lin3s7_blk lin3s7_cells lin3r19_jump.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition gB (P : nat) (rho : N) : N := cellsW (blkN P rho).
Section Ranges.
Variable P : nat.
Let l := LpN P.
Lemma blkS_0 : blkN (S P) 0 = pDp :: blkN P (LpN P - 1).
Proof. reflexivity. Qed.
Lemma blkS_D rho : 1 <= rho <= LpN P -> blkN (S P) rho = pD :: blkN P (rho - 1).
Proof.
  intro H. cbn [blkN]. destruct (N.eqb_spec rho 0); [lia|]. destruct (N.leb_spec rho (LpN P)); [reflexivity|lia].
Qed.
Lemma blkS_C rho : LpN P + 1 <= rho <= 2 * LpN P -> blkN (S P) rho = pC :: blkN P (rho - LpN P - 1).
Proof.
  intro H. cbn [blkN]. destruct (N.eqb_spec rho 0); [lia|]. destruct (N.leb_spec rho (LpN P)); [lia|].
  destruct (N.leb_spec rho (2 * LpN P)); [reflexivity|lia].
Qed.
Lemma blkS_Bp : blkN (S P) (2 * LpN P + 1) = pBp :: blkN P (LpN P - 1).
Proof.
  pose proof (LpN_pos P). cbn [blkN]. destruct (N.eqb_spec (2 * LpN P + 1) 0); [lia|].
  destruct (N.leb_spec (2 * LpN P + 1) (LpN P)); [lia|]. destruct (N.leb_spec (2 * LpN P + 1) (2 * LpN P)); [lia|].
  destruct (N.eqb_spec (2 * LpN P + 1) (2 * LpN P + 1)); [reflexivity|lia].
Qed.
Lemma blkS_B rho : 2 * LpN P + 2 <= rho <= 3 * LpN P + 1 -> blkN (S P) rho = pB :: blkN P (rho - 2 * LpN P - 2).
Proof.
  intro H. pose proof (LpN_pos P). cbn [blkN]. destruct (N.eqb_spec rho 0); [lia|].
  destruct (N.leb_spec rho (LpN P)); [lia|]. destruct (N.leb_spec rho (2 * LpN P)); [lia|].
  destruct (N.eqb_spec rho (2 * LpN P + 1)); [lia|]. destruct (N.leb_spec rho (3 * LpN P + 1)); [reflexivity|lia].
Qed.
Lemma blkS_A rho : 3 * LpN P + 2 <= rho -> blkN (S P) rho = pA :: blkN P (rho - 3 * LpN P - 2).
Proof.
  intro H. pose proof (LpN_pos P). cbn [blkN]. destruct (N.eqb_spec rho 0); [lia|].
  destruct (N.leb_spec rho (LpN P)); [lia|]. destruct (N.leb_spec rho (2 * LpN P)); [lia|].
  destruct (N.eqb_spec rho (2 * LpN P + 1)); [lia|]. destruct (N.leb_spec rho (3 * LpN P + 1)); [lia|reflexivity].
Qed.
End Ranges.
Definition RoundP (P : nat) : Prop :=
  (forall rho, 1 <= rho < LpN P -> gB P (rho - 1) + 3 = gB P rho \/ gB P (rho - 1) + 3 = gB P rho + 4) /\
  (gB P 0 = gB P (LpN P - 1) \/ gB P 0 = gB P (LpN P - 1) + 4).
Theorem blk_round_all P : RoundP P.
Proof.
  induction P as [|P [IA IB]].
  - split; [intros rho H; cbn [LpN] in H; lia | left; reflexivity].
  - pose proof (LpN_pos P) as Hl. unfold RoundP, gB in *. rewrite LpN_S. split.
    + intros rho H.
      destruct (N.eq_dec rho 1) as [->|H1].
      { rewrite (blkS_D P 1) by lia. replace (1 - 1) with 0 by lia. rewrite blkS_0. cbn [cellsW ccl].
        destruct IB; lia. }
      destruct (N.le_gt_cases rho (LpN P)) as [H2|H2].
      { rewrite (blkS_D P rho), (blkS_D P (rho - 1)) by lia. cbn [cellsW ccl].
        destruct (IA (rho - 1) ltac:(lia)) as [E|E]; lia. }
      destruct (N.eq_dec rho (LpN P + 1)) as [->|H3].
      { rewrite (blkS_C P (LpN P + 1)), (blkS_D P (LpN P + 1 - 1)) by lia. cbn [cellsW ccl].
        replace (LpN P + 1 - 1 - 1) with (LpN P - 1) by lia. replace (LpN P + 1 - LpN P - 1) with 0 by lia.
        destruct IB; lia. }
      destruct (N.le_gt_cases rho (2 * LpN P)) as [H4|H4].
      { rewrite (blkS_C P rho), (blkS_C P (rho - 1)) by lia. cbn [cellsW ccl].
        destruct (IA (rho - LpN P - 1) ltac:(lia)) as [E|E];
          replace (rho - LpN P - 1 - 1) with (rho - 1 - LpN P - 1) in E by lia; lia. }
      destruct (N.eq_dec rho (2 * LpN P + 1)) as [->|H5].
      { rewrite blkS_Bp. rewrite (blkS_C P (2 * LpN P + 1 - 1)) by lia. cbn [cellsW ccl].
        replace (2 * LpN P + 1 - 1 - LpN P - 1) with (LpN P - 1) by lia. lia. }
      destruct (N.eq_dec rho (2 * LpN P + 2)) as [->|H6].
      { rewrite (blkS_B P (2 * LpN P + 2)) by lia. replace (2 * LpN P + 2 - 1) with (2 * LpN P + 1) by lia.
        rewrite blkS_Bp. cbn [cellsW ccl]. replace (2 * LpN P + 2 - 2 * LpN P - 2) with 0 by lia. destruct IB; lia. }
      destruct (N.le_gt_cases rho (3 * LpN P + 1)) as [H7|H7].
      { rewrite (blkS_B P rho), (blkS_B P (rho - 1)) by lia. cbn [cellsW ccl].
        destruct (IA (rho - 2 * LpN P - 2) ltac:(lia)) as [E|E];
          replace (rho - 2 * LpN P - 2 - 1) with (rho - 1 - 2 * LpN P - 2) in E by lia; lia. }
      destruct (N.eq_dec rho (3 * LpN P + 2)) as [->|H8].
      { rewrite (blkS_A P (3 * LpN P + 2)), (blkS_B P (3 * LpN P + 2 - 1)) by lia. cbn [cellsW ccl].
        replace (3 * LpN P + 2 - 1 - 2 * LpN P - 2) with (LpN P - 1) by lia.
        replace (3 * LpN P + 2 - 3 * LpN P - 2) with 0 by lia. destruct IB; lia. }
      { rewrite (blkS_A P rho), (blkS_A P (rho - 1)) by lia. cbn [cellsW ccl].
        destruct (IA (rho - 3 * LpN P - 2) ltac:(lia)) as [E|E];
          replace (rho - 3 * LpN P - 2 - 1) with (rho - 1 - 3 * LpN P - 2) in E by lia; lia. }
    + rewrite blkS_0. cbn [cellsW ccl].
      destruct P as [|P'].
      * cbn. left. reflexivity.
      * assert (H5 : 5 <= LpN (S P')) by (rewrite LpN_S; pose proof (LpN_pos P'); lia).
        rewrite (blkS_A (S P') (4 * LpN (S P') + 1 - 1)) by lia. cbn [cellsW ccl].
        replace (4 * LpN (S P') + 1 - 1 - 3 * LpN (S P') - 2) with (LpN (S P') - 1 - 1) by lia.
        destruct (IA (LpN (S P') - 1) ltac:(lia)) as [E|E]; lia.
Qed.
Theorem blk_round P rho : 1 <= rho < LpN P -> gB P (rho - 1) + 3 = gB P rho \/ gB P (rho - 1) + 3 = gB P rho + 4.
Proof. exact (proj1 (blk_round_all P) rho). Qed.
Theorem blk_ends P : gB P 0 = gB P (LpN P - 1) \/ gB P 0 = gB P (LpN P - 1) + 4.
Proof. exact (proj2 (blk_round_all P)). Qed.
Lemma dsum_app A B : dsum (A ++ B) = (dsum A + dsum B)%nat.
Proof. induction A as [|d A IH]; cbn [app dsum]; lia. Qed.
Lemma dsum_dg w : N.of_nat (dsum (dg w)) = cellsW w.
Proof.
  induction w as [|x w IH]; [reflexivity|]. cbn [dg cellsW]. rewrite dsum_app, Nat2N.inj_add, IH.
  destruct x; cbn; lia.
Qed.
Lemma len_dg w : length (dg w) = (2 * length w)%nat.
Proof. induction w as [|x w IH]; [reflexivity|]. cbn [dg length]. rewrite length_app, IH. destruct x; cbn; lia. Qed.
Definition levF (F : fam) : nat := match F with FE P _ | FO P _ | FVE P | FVO P => P end.
Definition baseF (F : fam) : N :=
  match F with
  | FE P T => 8 + 6 * N.of_nat P + N.of_nat (tlen T)
  | FO P T => 11 + 6 * N.of_nat P + N.of_nat (tlen T)
  | FVE P => 4 + 6 * N.of_nat P
  | FVO P => 7 + 6 * N.of_nat P
  end.
Definition isOdd (F : fam) : bool := match F with FO _ _ | FVO _ => true | _ => false end.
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
  cbn [dsum length]. rewrite !dsum_app, !length_app, len_dg. cbn [dsum length].
  rewrite cellsW_app. cbn [cellsW length].
  pose proof (dsum_dg u) as E. pose proof (tlen_tailOf x) as E2.
  assert (Ec : N.of_nat (N.to_nat (ccl x)) = ccl x) by apply N2Nat.id.
  lia.
Qed.
Lemma blk_ne P rho : (1 <= P)%nat -> blkN P rho <> [].
Proof. intros HP E. pose proof (blkN_length P rho) as L. rewrite E in L. cbn in L. lia. Qed.
Theorem cells_fam F s : famOK F -> s <= maxSN F ->
  N.of_nat (cellsFN F s) = baseF F + hdF F s + gB (levF F) (rrF F s).
Proof.
  intros HF Hs. unfold cellsFN, gB. destruct F as [P T|P T|P|P]; cbn [phiFN fst snd baseF hdF rrF isOdd levF].
  - unfold phiEN. rewrite blkFast_eq, rl_enc. cbn [dsum length]. rewrite dsum_app, length_app, len_dg, blkN_length.
    cbn [dsum length]. rewrite !Nat2N.inj_add, !Nat2N.inj_mul, dsum_dg. lia.
  - unfold phiON. rewrite !blkFast_eq.
    destruct (N.eqb_spec s 0); [|destruct (N.leb_spec s (LpN P))];
      rewrite rl_enc; cbn [dsum length]; rewrite dsum_app, length_app, len_dg, blkN_length;
      cbn [dsum length]; rewrite !Nat2N.inj_add, !Nat2N.inj_mul, dsum_dg; lia.
  - cbn [famOK] in HF. unfold phiVEN. cbn [fst snd]. rewrite blkFast_eq.
    rewrite (vbody_cells [] _ (blk_ne P s HF)), blkN_length. cbn [dsum length]. lia.
  - cbn [famOK] in HF. unfold phiVON, phiVO_hwN. rewrite !blkFast_eq.
    destruct (N.eqb_spec s 0); [|destruct (N.leb_spec s (LpN P))]; cbn [fst snd];
      rewrite vbody_cells by exact (blk_ne P _ HF); rewrite blkN_length; cbn [dsum length]; lia.
Qed.
Theorem round04 F s : famOK F -> 1 <= s <= maxSN F -> usedFN F s 1 = 0 \/ usedFN F s 1 = 4.
Proof.
  intros HF Hs. unfold usedFN.
  pose proof (cells_fam F s HF ltac:(lia)) as E1. pose proof (cells_fam F (s - 1) HF ltac:(lia)) as E0.
  destruct F as [P T|P T|P|P]; cbn [maxSN] in Hs; cbn [hdF rrF isOdd levF] in E1, E0.
  - destruct (blk_round P s ltac:(lia)); lia.
  - destruct (N.eqb_spec s 0); [lia|]. destruct (N.eqb_spec (s - 1) 0) as [Z|Z].
    + replace s with 1 in * by lia. destruct (N.leb_spec 1 (LpN P)); [|pose proof (LpN_pos P); lia].
      replace (1 - 1) with 0 in * by lia. destruct (blk_ends P); lia.
    + destruct (N.leb_spec s (LpN P)); destruct (N.leb_spec (s - 1) (LpN P)); try lia.
      * destruct (blk_round P (s - 1) ltac:(lia)); replace (s - 1 - 1) with (s - 1 - 1) in *; lia.
      * replace s with (LpN P + 1) in * by lia. replace (LpN P + 1 - LpN P - 1) with 0 in E1 by lia.
        replace (LpN P + 1 - 1 - 1) with (LpN P - 1) in E0 by lia. destruct (blk_ends P); lia.
      * destruct (blk_round P (s - LpN P - 1) ltac:(lia)) as [B|B];
          replace (s - LpN P - 1 - 1) with (s - 1 - LpN P - 1) in B by lia; lia.
  - destruct (blk_round P s ltac:(lia)); lia.
  - destruct (N.eqb_spec s 0); [lia|]. destruct (N.eqb_spec (s - 1) 0) as [Z|Z].
    + replace s with 1 in * by lia. destruct (N.leb_spec 1 (LpN P)); [|pose proof (LpN_pos P); lia].
      replace (1 - 1) with 0 in * by lia. destruct (blk_ends P); lia.
    + destruct (N.leb_spec s (LpN P)); destruct (N.leb_spec (s - 1) (LpN P)); try lia.
      * destruct (blk_round P (s - 1) ltac:(lia)); lia.
      * replace s with (LpN P + 1) in * by lia. replace (LpN P + 1 - LpN P - 1) with 0 in E1 by lia.
        replace (LpN P + 1 - 1 - 1) with (LpN P - 1) in E0 by lia. destruct (blk_ends P); lia.
      * destruct (blk_round P (s - LpN P - 1) ltac:(lia)) as [B|B];
          replace (s - LpN P - 1 - 1) with (s - 1 - LpN P - 1) in B by lia; lia.
Qed.
Lemma used_succ F s k : famOK F -> s <= maxSN F -> k < s ->
  usedFN F s (k + 1) = usedFN F s k + usedFN F (s - k) 1.
Proof.
  intros HF Hs Hk.
  pose proof (used_psi F s k HF Hs ltac:(lia)) as E1. pose proof (used_psi F s (k + 1) HF Hs ltac:(lia)) as E2.
  pose proof (used_psi F (s - k) 1 HF ltac:(lia) ltac:(lia)) as E3.
  replace (s - k - 1) with (s - (k + 1)) in E3 by lia. lia.
Qed.
Theorem used_mod4 F s k : famOK F -> s <= maxSN F -> k <= s -> usedFN F s k mod 4 = 0.
Proof.
  intros HF Hs. induction k as [|k IH] using N.peano_ind; intro Hk.
  - unfold usedFN. rewrite N.sub_0_r. replace (3 * 0 + N.of_nat (cellsFN F s) - N.of_nat (cellsFN F s)) with 0 by lia.
    reflexivity.
  - rewrite <- N.add_1_r, (used_succ F s k HF Hs) by lia.
    destruct (round04 F (s - k) HF ltac:(lia)) as [E|E]; rewrite E.
    + rewrite N.add_0_r. apply IH. lia.
    + rewrite N.Div0.add_mod, IH by lia. reflexivity.
Qed.
Definition offF (F : fam) (s : N) : Z := (Z.of_N s - Z.of_N (rrF F s))%Z.
Theorem psi_fam_T F s : famOK F -> s <= maxSN F -> rrF F s < LpN (levF F) -> fzl (blkN (levF F) (rrF F s)) = true ->
  psi F s = (Z.of_N (Tv (blkN (levF F) (rrF F s))) - 4 * Z.of_N (nfrz (blkN (levF F) (rrF F s)))
             + 3 * offF F s - Z.of_N (baseF F) - Z.of_N (hdF F s) + 2 * Z.of_nat (levF F))%Z.
Proof.
  intros HF Hs Hr Hf. unfold psi, offF. rewrite <- nat_N_Z, cells_fam by assumption. unfold gB.
  destruct (blk_okW _ _ Hr Hf) as [_ Hv].
  pose proof (T_rel (blkN (levF F) (rrF F s))) as ET. rewrite Hv in ET.
  pose proof (cellsW_sD (blkN (levF F) (rrF F s))) as EC. rewrite blkN_length in EC.
  apply (f_equal Z.of_N) in ET. apply (f_equal Z.of_N) in EC.
  rewrite !N2Z.inj_add, !N2Z.inj_mul in ET, EC. rewrite nat_N_Z in EC. rewrite !N2Z.inj_add. lia.
Qed.
Fixpoint lastP (w : list ps) : ps := match w with [] => pBp | [x] => x | _ :: v => lastP v end.
Lemma lastP_cons x v : v <> [] -> lastP (x :: v) = lastP v.
Proof. destruct v; [congruence|reflexivity]. Qed.
Lemma fzl_tail x v : v <> [] -> fzl (x :: v) = true -> nfz x = true /\ fzl v = true.
Proof. destruct v; [congruence|]. cbn [fzl]. intros _ H. apply andb_prop in H. exact H. Qed.
Definition notBp (x : ps) : bool := match x with pBp => false | _ => true end.
Definition c4b (P : nat) (rho : N) : bool :=
  implb (fzl (blkN P rho) && notBp (lastP (blkN P rho))) (N.eqb (gB P (rho - 1) + 3) (gB P rho + 4)).
Lemma c4b_ok P : forallb (fun i => c4b P (N.of_nat i)) (seq 1 (N.to_nat (LpN P) - 1)) = true ->
  forall rho, 1 <= rho < LpN P -> fzl (blkN P rho) = true -> lastP (blkN P rho) <> pBp ->
  gB P (rho - 1) + 3 = gB P rho + 4.
Proof.
  intros H rho Hr Hf Hl. rewrite forallb_forall in H.
  assert (Hi : In (N.to_nat rho) (seq 1 (N.to_nat (LpN P) - 1))) by (apply in_seq; lia).
  specialize (H _ Hi). rewrite N2Nat.id in H. unfold c4b in H. rewrite Hf in H.
  destruct (lastP (blkN P rho)) eqn:E; try (cbn in H; apply N.eqb_eq in H; exact H). congruence.
Qed.
Lemma c4b_1 : forallb (fun i => c4b 1 (N.of_nat i)) (seq 1 (N.to_nat (LpN 1) - 1)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma c4b_2 : forallb (fun i => c4b 2 (N.of_nat i)) (seq 1 (N.to_nat (LpN 2) - 1)) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem cost4_fzl P : forall rho, 1 <= rho < LpN P -> fzl (blkN P rho) = true -> lastP (blkN P rho) <> pBp ->
  gB P (rho - 1) + 3 = gB P rho + 4.
Proof.
  induction P as [|P IH]; intros rho H Hf Hl; [cbn [LpN] in H; lia|].
  destruct P as [|[|P'']]; [exact (c4b_ok 1 c4b_1 rho H Hf Hl)|exact (c4b_ok 2 c4b_2 rho H Hf Hl)|].
  unfold gB in *. set (P := S (S P'')) in *.
  pose proof (LpN_pos P) as Hp. rewrite LpN_S in H.
  assert (Hne : forall r, blkN P r <> []) by (intro r; apply blk_ne; unfold P; lia).
  assert (Z0 : fzl (blkN P 0) = false).
  { unfold P. rewrite blkS_0. pose proof (blk_ne (S P'') (LpN (S P'') - 1) ltac:(lia)) as Ne.
    destruct (blkN (S P'') (LpN (S P'') - 1)); [congruence|reflexivity]. }
  assert (Ztop : forall x r, fzl (x :: blkN P r) = true -> nfz x = true /\ fzl (blkN P r) = true)
    by (intros x r; apply fzl_tail; apply Hne).
  destruct (N.eq_dec rho 1) as [->|H1].
  { rewrite (blkS_D P 1) in Hf by lia. replace (1 - 1) with 0 in Hf by lia. apply Ztop in Hf as [_ Hf]. congruence. }
  destruct (N.le_gt_cases rho (LpN P)) as [H2|H2].
  { rewrite (blkS_D P rho) in Hf, Hl |- * by lia. rewrite (blkS_D P (rho - 1)) by lia. apply Ztop in Hf as [_ Hf]. rewrite lastP_cons in Hl by apply Hne.
    cbn [cellsW ccl]. pose proof (IH (rho - 1) ltac:(lia) Hf Hl) as E. lia. }
  destruct (N.eq_dec rho ((LpN P) + 1)) as [->|H3].
  { rewrite (blkS_C P ((LpN P) + 1)) in Hf by lia. replace ((LpN P) + 1 - (LpN P) - 1) with 0 in Hf by lia. apply Ztop in Hf as [_ Hf]. congruence. }
  destruct (N.le_gt_cases rho (2 * (LpN P))) as [H4|H4].
  { rewrite (blkS_C P rho) in Hf, Hl |- * by lia. rewrite (blkS_C P (rho - 1)) by lia. apply Ztop in Hf as [_ Hf]. rewrite lastP_cons in Hl by apply Hne.
    cbn [cellsW ccl]. pose proof (IH (rho - (LpN P) - 1) ltac:(lia) Hf Hl) as E.
    replace (rho - (LpN P) - 1 - 1) with (rho - 1 - (LpN P) - 1) in E by lia; lia. }
  destruct (N.eq_dec rho (2 * (LpN P) + 1)) as [->|H5'].
  { rewrite blkS_Bp in Hf. apply Ztop in Hf as [Hn _]. discriminate. }
  destruct (N.eq_dec rho (2 * (LpN P) + 2)) as [->|H6].
  { rewrite (blkS_B P (2 * (LpN P) + 2)) in Hf by lia. replace (2 * (LpN P) + 2 - 2 * (LpN P) - 2) with 0 in Hf by lia. apply Ztop in Hf as [_ Hf]. congruence. }
  destruct (N.le_gt_cases rho (3 * (LpN P) + 1)) as [H7|H7].
  { rewrite (blkS_B P rho) in Hf, Hl |- * by lia. rewrite (blkS_B P (rho - 1)) by lia. apply Ztop in Hf as [_ Hf]. rewrite lastP_cons in Hl by apply Hne.
    cbn [cellsW ccl]. pose proof (IH (rho - 2 * (LpN P) - 2) ltac:(lia) Hf Hl) as E.
    replace (rho - 2 * (LpN P) - 2 - 1) with (rho - 1 - 2 * (LpN P) - 2) in E by lia; lia. }
  destruct (N.eq_dec rho (3 * (LpN P) + 2)) as [->|H8].
  { rewrite (blkS_A P (3 * (LpN P) + 2)) in Hf by lia. replace (3 * (LpN P) + 2 - 3 * (LpN P) - 2) with 0 in Hf by lia. apply Ztop in Hf as [_ Hf]. congruence. }
  { rewrite (blkS_A P rho) in Hf, Hl |- * by lia. rewrite (blkS_A P (rho - 1)) by lia. apply Ztop in Hf as [_ Hf]. rewrite lastP_cons in Hl by apply Hne.
    cbn [cellsW ccl]. pose proof (IH (rho - 3 * (LpN P) - 2) ltac:(lia) Hf Hl) as E.
    replace (rho - 3 * (LpN P) - 2 - 1) with (rho - 1 - 3 * (LpN P) - 2) in E by lia; lia. }
Qed.

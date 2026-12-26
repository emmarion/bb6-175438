From L3 Require lin3e22_aend lin3e58_hand.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e17_law lin3e98_inst lin3e106_link.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3c1_entry lin3e17_word lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e72_ind lin3e36_res lin3e51_wakef lin3e17_any lin3e84_seq lin3e72_join lin3e96_ind lin3e109_alt lin3e109_cst lin3e93_sweep lin3e15_psi lin3b1_jump lin3s7_blk lin3e112_cls lin3e112_join lin3e105_skel lin3e111_marg lin3e123_tg.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma lp_seq_ge m : (14 <= lp (seqL m))%nat.
Proof. induction m as [|m IH]; [vm_compute; repeat constructor|]. rewrite lp_S. lia. Qed.
Lemma ea_start m Fb0 : Nat.even m = true ->
  let m0 := S m in let l := seqL m in
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (lin3e63_step.kOf l - i0K ka - 1)%nat in
  let V := VO m0 l Fb0 in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
  let g := gOf ka nn in let h := hOf ka nn in let I := V - (g - b) in
  fitsT (K1, [], S q, 4 * I + 28 - h) ((K1, 0%nat, S q, bres (4 * I + 28 - h)), 1000000000).
Proof.
  intros Em m0 l ka p P0 nn V q b g h I.
  assert (Ho : Nat.odd m0 = true) by (unfold m0; rewrite Nat.odd_succ; exact Em).
  destruct (odd_premises m0 l ltac:(unfold m0; lia) Ho (memo_seq_closed m) Fb0) as (_ & _ & _ & _ & _ & _ & _ & A1 & A2 & A3 & A4 & _).
  cbv zeta in A1, A2, A3, A4. fold ka p P0 nn V q b g h I in A1, A2, A3, A4.
  assert (ED : p4 (S q) = 4 * 4 ^ Z.of_nat q) by (rewrite p4S', p4_eq; reflexivity).
  set (D := 4 * 4 ^ Z.of_nat q) in *.
  split.
  - unfold fits. repeat split. left. split; [apply bres_lt|reflexivity].
  - exists (4 * I + 28 - h - 2 * D). split.
    + unfold Mg. right. rewrite ED. lia.
    + unfold zl, UU. rewrite ED. change (2 ^ 32) with 4294967296. lia.
Qed.
Lemma eb_start m Fb1 : Nat.even m = false ->
  fitsA (scE m Fb1) ((K1, 1%nat, (qE m - 1)%nat, bres (Ew (WcE m) - Z.of_nat (GE m Fb1))), 3 * 2 ^ 30, 2 ^ 20).
Proof.
  intro Em. destruct (even_S m Em) as [He Hm].
  destruct (even_premises (S m) (seqL m) (FbStop m Fb1) Hm He (memo_seq_closed m) (FbStop_real m Fb1 Em))
    as (_ & _ & _ & _ & _ & _ & N1 & N2 & A1 & A2 & A3 & A4 & A5).
  destruct (eb_seq m Fb1 Em) as (Q1 & _). cbv zeta in N1, N2, A1, A2, A3, A4, A5, Q1.
  pose proof (lp_seq_ge m) as HL.
  set (q := qE m) in *. set (P := (q - 1)%nat).
  assert (Hq : (64 <= q)%nat) by (unfold q; lia).
  set (rho := (LpN P - 4)%N).
  assert (H5 : (5 <= LpN P)%N) by (rewrite LpN_eq; pose proof (lin3c1_entry.Lp_ge5 P ltac:(unfold P; lia)); lia).
  assert (Hr : (rho < LpN P)%N) by (unfold rho; lia).
  pose proof (lin3e15_psi.idx3 (blkN P rho) (lin3e17_word.okG_fex _ (lin3e15_psi.blk_okG P rho Hr))) as E3.
  rewrite (lin3e15_psi.idx_blkN P rho Hr), blkN_length, lin3e17_any.Ew_Ev in E3.
  pose proof (lin3e22_aend.cellsW_le3 (blkN P rho)) as C3. rewrite blkN_length in C3.
  pose proof (lin3e17_law.LpN_Z P) as EL. replace (S P) with q in EL by (unfold P; lia).
  assert (Hhc : (lin3e58_hand.hcost q <= 4)%nat) by (unfold lin3e58_hand.hcost; destruct (snd _); lia).
  assert (EZ : 4 * p4 P = 4 ^ Z.of_nat q) by (rewrite <- p4S', p4_eq; f_equal; unfold P; lia).
  pose proof (BQ_UU q Hq) as BU. pose proof (BQ_ge q) as BG. rewrite p4_eq in BU. unfold UU in BU. change (2 ^ 32) with 4294967296 in BU.
  set (Zq := 4 ^ Z.of_nat q) in *.
  set (hh := hE m) in *. set (II := IE m Fb1) in *.
  unfold fitsA. cbv beta iota. split.
  - unfold fits. repeat split. left. split; [apply bres_lt|reflexivity].
  - split; [discriminate|].
    exists 0%nat, (Ew (blkN P rho) - Z.of_nat (GE m Fb1)), (4 * p4 P - (Ew (blkN P rho) - Z.of_nat (GE m Fb1))).
    split; [reflexivity|]. split; [lia|].
    fold q hh II. rewrite EZ. unfold UU. change (2 ^ 32) with 4294967296. change (2 ^ 30) with 1073741824. change (2 ^ 20) with 1048576.
    set (cw := Z.of_N (cellsW (blkN P rho))) in *.
    assert (EP : Z.of_nat P = Z.of_nat q - 1) by (unfold P; lia).
    assert (Er : Z.of_N rho = Z.of_N (LpN P) - 4) by (unfold rho; lia).
    lia.
Qed.

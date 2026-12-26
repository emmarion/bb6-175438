From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e51_wakef lin3e52_even lin3s3_vdesc lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d16_seeds lin3d18_frame lin3d24_leftend lin3d38_level0 lin3e16_child lin3e23_body lin3e25_body lin3e67_pre lin3e69_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e67_step lin3e70_chk lin3e70_step lin3e72_run lin3e72_ind lin3e72_join lin3e84_even lin3e84_seq lin3e101_pre lin3e91_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fzB_mk6 q R : lin3e51_wakef.fzB q R = mk6 *> [S0]^^0 *> ([S1] *> rs (T1 :: lin3e51_wakef.fzr q) R).
Proof. reflexivity. Qed.
Lemma Fin_fzrest q R : Fin R -> Fin ([S1] *> rs (T1 :: lin3e51_wakef.fzr q) R).
Proof. intro H. rewrite lin3b1_jump.rs_flat. apply (Fin_app [S1]). apply Fin_app. exact H. Qed.
Theorem child_seq2 n (a : N) (G : nat) X : Nat.even n = false ->
  16 * FF (2 * lp (seqL n) + 4) <= Z.of_N a + 2 -> Fin X ->
  exists sf nf gf, (sf <= 2 * Lp (S (lp (seqL (S n)))))%nat /\
    Z.of_nat gf = UO (S (lp (seqL (S n)))) lin3t_round.t1 sf + (Z.of_N a + 2 - tAS n + eAz (S (S n))) /\
    Z.of_nat nf + 3 * Z.of_nat sf + 6 = tAS n /\
    Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
    cfgR (ls 0inf (map N.to_nat (pinchK n) ++ KA)) nf (enc (phiO (S (lp (seqL (S n)))) sf))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Proof.
  intros En Ha HX. pose proof (memo_seq_closed n) as HR. pose proof HR as (HS & HN & HL & HNA).
  pose proof (lev_p (S n) (seqL n) ltac:(lia) HN HL) as Ep.
  assert (EQ : pk (S (S (S n))) = S (lp (seqL (S n)))) by (rewrite lp_S; cbn [pk Lp] in *; lia).
  destruct (even_S n En) as [He H2n].
  pose proof (preI_even2 (S n) (seqL n) H2n He HR (Z.of_N (a + 2)) ltac:(lia)) as PI.
  pose proof (tA_lbE (S n) (seqL n) H2n He HN HL) as HtA.
  assert (HF0 : 0 <= FF (2 * lp (seqL n) + 4) * FF (2 * lp (seqL n) + 4)) by nia.
  rewrite N2Z.id in PI.
  destruct (PI G X HX) as (sf & nf & gf & HsL & Eg & EN & Rn). rewrite EQ in HsL, Eg, Rn.
  exists sf, nf, gf. split; [exact HsL|]. unfold tAS. rewrite En. split; [lia|]. split; [lia|].
  change (retS ([2%nat; N.to_nat (a + 2)] ++ ?K) ?v) with (retS (2%nat :: N.to_nat (a + 2) :: K) v) in Rn.
  rewrite retS_two in Rn. replace (N.to_nat (a + 2) - 2)%nat with (N.to_nat a) in Rn by lia.
  assert (EK1 : map N.to_nat (pinchK n) =
                K1Z (lp (seqL n)) (lc (seqL n)) (kOf (seqL n)) (lgA (seqL n)) (lgB (seqL n)) ++ map N.to_nat (lTkA (seqL n))).
  { destruct (evC_facts _ _ _ _ _ _ _ (evC_real (S n) (seqL n) H2n He HR)) as (_ & _ & _ & _ & _ & Haff & HmR0 & _).
    unfold pinchK. cbn [seqL]. rewrite En. cbn [lTkA nextE]. unfold nTkAe. cbn [app skipn]. unfold K1Z. rewrite !map_cons, map_app.
    destruct HN as (Hp & HgA & HgB & HCs). rewrite (deb_dstk _ _ _ _ Hp HgA HgB HCs _ Haff).
    replace (N.to_nat (reTokE (seqL n))) with (3 + Z.to_nat (mRE (lp (seqL n)) (lc (seqL n)) (kOf (seqL n)) (lgA (seqL n)) (lgB (seqL n))))%nat
      by (unfold reTokE; lia).
    reflexivity. }
  rewrite EK1. exact Rn.
Qed.
Theorem root_law n (Zc : N) R : Nat.even n = false ->
  16 * FF (2 * lp (seqL n) + 4) <= Z.of_N Zc + 1 -> Fin R ->
  exists sf nf gf, (sf <= 2 * Lp (S (lp (seqL (S n)))))%nat /\
    Z.of_nat gf = UO (S (lp (seqL (S n)))) lin3t_round.t1 sf + (Z.of_N Zc + 1 - tAS n + eAz (S (S n))) /\
    Z.of_nat nf + 3 * Z.of_nat sf + 6 = tAS n /\
    lin3w_wipe.CHr 0inf (map N.to_nat (pinchK n) ++ KA) (repeat Tp (N.to_nat Zc)) (lin3e51_wakef.fzB (S (lp (seqL (S n)))) R) -[tm]->+
    cfgR (ls 0inf (map N.to_nat (pinchK n) ++ KA)) nf (enc (phiO (S (lp (seqL (S n)))) sf))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> lin3e51_wakef.fzB (S (lp (seqL (S n)))) R).
Proof.
  intros En HZ HR. set (q := S (lp (seqL (S n)))).
  assert (HF1 : 1 <= FF (2 * lp (seqL n) + 4)) by (unfold FF; apply (Z.pow_le_mono_r 4 0); lia).
  destruct (child_seq2 n (Zc - 1) 0 ([S1] *> rs (T1 :: lin3e51_wakef.fzr q) R) En ltac:(lia) (Fin_fzrest q R HR))
    as (sf & nf & gf & Hs & Eg & En' & Rn).
  exists sf, nf, gf. split; [exact Hs|]. split; [subst q; lia|]. split; [exact En'|].
  pose proof (pinchK_ge2 n) as HK.
  pose proof (lin3e52_even.walk_outX (map N.to_nat (pinchK n)) [] (repeat Tp (N.to_nat Zc)) (lin3e51_wakef.fzB q R)) as W.
  rewrite app_nil_r in W. cbn [app] in W.
  assert (ES : N.to_nat Zc = S (N.to_nat (Zc - 1))) by lia.
  specialize (W HK ltac:(rewrite ES; reflexivity)).
  rewrite ES in W at 2. rewrite rs_tl0_rep in W.
  unfold lin3w_wipe.CHr in *. rewrite lin3s3_vdesc.ls_app4 in Rn |- *.
  eapply progress_trans; [exact W|]. rewrite fzB_mk6. fold q in Rn. exact Rn.
Qed.

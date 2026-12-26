From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3e51_blife lin3e52_even lin3e52_odd lin3e53_link lin3e61_bnd lin3s3_vdesc.
From L3 Require Import lin3b1_jump lin3c3_marker lin3d24_leftend lin3d38_level0 lin3e17_val lin3e63_step lin3e70_chk lin3e70_step lin3e72_ind lin3e72_join lin3e55_chk lin3e50_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e23_body lin3e25_body lin3d25_train lin3e50_btrain lin3e56_memo lin3e60_c0.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e84_even lin3e84_seq lin3e74_stk lin3e77_real.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma pinchK_ge2 n : Forall (le 2%nat) (map N.to_nat (pinchK n)).
Proof.
  destruct (memo_seq_closed (S n)) as ((HKA & _) & _).
  rewrite top_token in HKA. cbn [map] in HKA.
  apply Forall_inv_tail in HKA. apply Forall_inv_tail in HKA. exact HKA.
Qed.
Lemma forallb_of K : Forall (le 2%nat) (map N.to_nat K) -> forallb (N.leb 2) K = true.
Proof.
  induction K as [|t K IH]; intro H; [reflexivity|]. cbn [map] in H. cbn [forallb].
  apply andb_true_intro. split; [apply N.leb_le; pose proof (Forall_inv H); lia | apply IH, (Forall_inv_tail H)].
Qed.
Theorem leftO n : Nat.even n = true -> LbotO (seqL n) = ls 0inf (map N.to_nat (pinchK n) ++ lin3d24_leftend.KA).
Proof.
  intro E. unfold LbotO. rewrite (pinchK_odd n E), map_app, deb_seq, <- app_assoc. reflexivity.
Qed.
Theorem leftE n Fb : Nat.even n = false -> LbotE (seqL n) Fb = ls 0inf (map N.to_nat (pinchK n) ++ lin3d24_leftend.KA).
Proof.
  intro E. destruct (even_S n E) as [He H2n]. pose proof (memo_seq_closed n) as HR.
  destruct (evC_facts _ _ _ _ _ _ _ (evC_real (S n) (seqL n) H2n He HR)) as (_ & _ & _ & _ & _ & _ & HmR0 & _).
  unfold LbotE, lin3e55_chk.LAZ. rewrite (pinchK_even n E), !map_app, deb_seq. cbn [map app].
  replace (N.to_nat (reTokE (seqL n))) with (3 + Z.to_nat (mRE (lp (seqL n)) (lc (seqL n)) (kOf (seqL n)) (lgA (seqL n)) (lgB (seqL n))))%nat
    by (unfold reTokE; lia).
  rewrite <- lin3s3_vdesc.ls_app4. cbn [app]. rewrite <- app_assoc. reflexivity.
Qed.
Section Odd.
Variables (n : nat) (P : nat) (s c : N).
Hypothesis HP : (2 <= P)%nat.
Hypothesis Hs1 : (1 <= s)%N.
Hypothesis Hs2 : (s <= 2 * LpN P)%N.
Definition aO : N := (4 + 3 * s + c)%N.
Definition XO : side := retS (map N.to_nat (lin3s3_vdesc.vKN 1 (P - 2))) (rs (tl0 lin3e52_odd.WdV) 0inf).
Lemma freeO_some : lin3e52_odd.freeO (FVO P, s, c) (pinchK n) = Some (P, lin3e52_odd.tok s c).
Proof.
  cbn [lin3e52_odd.freeO].
  replace (Nat.leb 2 P) with true by (symmetry; apply Nat.leb_le; exact HP).
  replace (1 <=? s)%N with true by (symmetry; apply N.leb_le; exact Hs1).
  replace (s <=? 2 * lin3e0_fastphi.LpF P)%N with true by (symmetry; apply N.leb_le; rewrite lin3e0_fastphi.LpF_eq; exact Hs2).
  rewrite (forallb_of _ (pinchK_ge2 n)). reflexivity.
Qed.
Lemma Fin_XO : lin3e25_body.Fin XO.
Proof. apply lin3e53_link.Fin_retS. apply lin3e53_link.Fin_rs. Qed.
Theorem sweepO_pinch :
  lin3e50_sweep.rden (FVO P, s, c) (ls 0inf (map N.to_nat (pinchK n) ++ lin3d24_leftend.KA)) 0inf -[tm]->+
  Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat aO) *> mk6 *> [S0]^^0 *> XO)).
Proof.
  pose proof (lin3e52_odd.freeO_ok _ _ _ _ freeO_some) as R.
  rewrite lin3e53_link.toksO_split in R by (unfold lin3e52_odd.tok; lia).
  replace (lin3e52_odd.tok s c - 2)%N with aO in R by (unfold lin3e52_odd.tok, aO; lia).
  exact R.
Qed.
End Odd.
Section Even.
Variables (n : nat) (P s c : nat) (Kp : list nat) (q sp np : nat) (U : list nat) (g : nat).
Hypothesis HP : (1 <= P)%nat.
Hypothesis Hs : (s <= Lp P - 1)%nat.
Hypothesis HKp : Forall (le 2%nat) Kp.
Hypothesis Hq : (2 <= q)%nat.
Hypothesis Hsp : (sp <= 2 * Lp q)%nat.
Hypothesis HU : Forall (fun x => (x <= 1)%nat) U.
Hypothesis HW : lin3e52_even.fwK Kp = enc (2%nat :: U ++ [1%nat]).
Hypothesis HPh : phiO q sp = 2%nat :: U ++ [0%nat].
Hypothesis Hroom : (3 * S s + c + lin3e51_blife.clO q sp = 2 + (3 * sp + 21 + 8 * Lp (q - 1) + 4 * (q - 1) + g))%nat.
Definition aE : N := N.of_nat (7 + 3 * sp + np).
Definition XE : side := retS (lin3e51_blife.dstk (q - 1)) (rs [T0] ([S1] *> [S0]^^g *> lin3e52_even.fzV P 0inf)).
Lemma Fin_XE : lin3e25_body.Fin XE.
Proof.
  apply lin3e53_link.Fin_retS. rewrite rs_flat. apply lin3e25_body.Fin_app. apply (lin3e25_body.Fin_app [S1]).
  apply lin3e25_body.Fin_pow. apply lin3e61_bnd.Fin_fzV61.
Qed.
Theorem sweepE_pinch :
  cfgR (ls (ls 0inf (map N.to_nat (pinchK n) ++ lin3d24_leftend.KA)) (Kp ++ [O; np])) c
       (enc (fst (phiF (FVE P) s))) (tc (snd (phiF (FVE P) s)) *> 0inf) -[tm]->+
  Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat aE) *> mk6 *> [S0]^^0 *> XE)).
Proof.
  pose proof (lin3e52_even.chainE P s c Kp q sp np U (map N.to_nat (pinchK n)) (3 * S s + c - 2) g HP Hs HKp Hq Hsp HU HW HPh
                (pinchK_ge2 n) ltac:(lia) ltac:(lia)) as R.
  rewrite !retS_app in R. cbn [retS] in R.
  replace (6 + 3 * sp + (3 + np) - 2)%nat with (N.to_nat aE) in R by (unfold aE; lia).
  exact R.
Qed.
End Even.
Lemma XE_train P q g : (1 <= q)%nat ->
  mk6 *> [S0]^^0 *> XE P q g = trainR (map N.to_nat (lin3e17_val.dtsN q)) (lin3e50_btrain.Db *> [S0]^^g *> lin3e52_even.fzV P 0inf).
Proof.
  intro Hq. unfold XE. rewrite lin3e60_c0.dts_dtsN. replace q with (S (q - 1)) at 2 by lia.
  exact (lin3e60_c0.tail_train (q - 1) _).
Qed.

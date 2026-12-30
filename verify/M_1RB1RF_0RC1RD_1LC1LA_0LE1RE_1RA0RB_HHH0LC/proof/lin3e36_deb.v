From L3 Require Import c1_to_s8_bor c2_to_c9_glue d20_to_d32_climb d25_to_s5_absorb e0_to_e0_fastphi e19_to_e29_pass e1b_to_e1b_sim8 r_to_t_count.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3b1_jump lin3s7_blk lin3e9_inst lin3e19_cert lin3e35_kap.
Import lin3t_round lin3k_phi lin3b1_jump lin3c2_phi lin3s7_blk lin3e0_fastphi lin3e9_inst lin3e19_step lin3e19_cert lin3e35_kap.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Lemma dsw_eq P : (1 <= P)%nat -> exists c,
  dsweep (lin3m3_child.VplN (S P)) tE = Some (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2)), tE, c).
Proof.
  intro HP. destruct (child7_plain P tE HP (or_introl eq_refl)) as [c Hc]. exists c.
  rewrite lin3m3_child.VplN_eq, Hc.
  rewrite lin3c1_cfast2.phiONW2_phiON, lin3e0_fastphi.LpF_eq, <- lin3d31_orbit.phiO_N.
  replace (N.to_nat (2 * LpN P - 2)) with (2 * Lp P - 2)%nat by (rewrite LpN_eq; lia). reflexivity.
Qed.
Theorem debB_all P : (1 <= P)%nat -> debB P = true.
Proof. intro HP. destruct (dsw_eq P HP) as [c Hc]. unfold debB. rewrite Hc. apply rts_eqb_refl. Qed.
Theorem debc_nb P : (1 <= P)%nat -> ~ In pBp (blk P (Lp P - 2)) -> debc P = 4%nat.
Proof.
  intros HP Hb.
  unfold debc. rewrite lin3m3_child.VplN_eq. unfold Vpl, WP. rewrite (WP_split P HP). cbn [dg pdig app].
  change (1 :: 0 :: dg (blk P (Lp P - 2)) ++ [0])%nat with ([1;0] ++ dg (blk P (Lp P - 2)) ++ [0])%nat.
  rewrite (dsweep_dig [1;0]%nat _ tE ltac:(discriminate) ltac:(repeat constructor) (or_introl eq_refl)).
  pose proof (lin3d32_rho.rnd_end _ Hb) as He. destruct (rnd (blk P (Lp P - 2))) as [[w' c] e]. cbn [snd] in He. subst e. reflexivity.
Qed.
Local Open Scope N_scope.
Definition nb (w : list ps) : Prop := ~ In pBp w.
Lemma debc_blkN P : (1 <= P)%nat -> nb (blkN P (LpN P - 2)) -> debc P = 4%nat.
Proof.
  intros HP H. apply debc_nb; [exact HP|]. pose proof (Lp_ge5 P HP).
  rewrite <- blkN_eq. replace (N.of_nat (Lp P - 2)) with (LpN P - 2) by (rewrite LpN_eq; lia). exact H.
Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let k := (ka - 1)%nat.
Theorem debB_K : debB (P0K ka) = true.
Proof. apply debB_all. unfold P0K. lia. Qed.
Theorem debc_K : debc (P0K ka) = 4%nat.
Proof.
  apply debc_blkN; [unfold P0K; lia|].
  apply (proj2 (near_B k 2 (P0K ka) 2 ltac:(unfold k;lia) ltac:(lia) ltac:(lia)
     ltac:(unfold P0K,lK,k; lia))).
Qed.
Theorem debc_cK : debc (2 * PK ka + 3) = 4%nat.
Proof.
  apply debc_blkN; [lia|].
  apply (proj2 (child_width k 0 (2 * PK ka + 3) 2 1 ltac:(unfold k;lia) ltac:(lia) ltac:(lia)
     ltac:(change (LpN 0) with 1; unfold PK,P0K,lK,k; lia)) eq_refl).
Qed.
End Kappa.

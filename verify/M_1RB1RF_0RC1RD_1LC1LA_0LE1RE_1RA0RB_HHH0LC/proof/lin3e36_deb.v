From L3 Require Import b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c2_to_c9_glue d31_to_e16_pi d40_to_r20_jumpc e17_to_e19_step.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3b1_jump lin3s7_blk lin3e0_fastphi lin3e9_inst lin3e19_cert lin3e35_kap.
Import lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3s7_blk lin3e0_fastphi lin3e9_inst lin3e19_step lin3e19_cert lin3e35_kap.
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
Lemma rnd_end w : ~ In pBp w -> snd (rnd w) = true.
Proof.
  intro Hb. pose proof (rndc_carry w Hb) as H. unfold rnd.
  destruct (rndc false w) as [[w1 c1] e1]. destruct (rndc true w) as [[w2 c2] e2]. destruct H as [H _]. exact H.
Qed.
Theorem debc_nb P : (1 <= P)%nat -> ~ In pBp (blk P (Lp P - 2)) -> debc P = 4%nat.
Proof.
  intros HP Hb. pose proof (Lp_ge5 P HP) as HL.
  unfold debc. rewrite lin3m3_child.VplN_eq. unfold Vpl, WP. rewrite (WP_split P HP). cbn [dg pdig app].
  change (1 :: 0 :: dg (blk P (Lp P - 2)) ++ [0])%nat with ([1;0] ++ dg (blk P (Lp P - 2)) ++ [0])%nat.
  rewrite (dsweep_dig [1;0]%nat _ tE ltac:(discriminate) ltac:(repeat constructor) (or_introl eq_refl)).
  pose proof (rnd_end _ Hb) as He. destruct (rnd (blk P (Lp P - 2))) as [[w' c] e]. cbn [snd] in He. subst e. reflexivity.
Qed.
Local Open Scope N_scope.
Definition nb (w : list ps) : Prop := ~ In pBp w.
Lemma nb_cons x w : x <> pBp -> nb w -> nb (x :: w).
Proof. intros Hx Hw [H|H]; [congruence | exact (Hw H)]. Qed.
Lemma nb_repA m w : nb w -> nb (repeat pA m ++ w).
Proof. intro H. induction m as [|m IH]; [exact H|]. cbn [repeat app]. apply nb_cons; [discriminate | exact IH]. Qed.
Lemma nb_tail n j : (2 <= n)%nat -> j <= 6 -> j <> 2 -> nb (blkN n (N.of_nat n + j)).
Proof.
  intros Hn Hj Hj2. induction n as [|n IH]; [lia|]. destruct (Nat.eq_dec n 1) as [->|Hn1].
  - assert (Hc : j = 0 \/ j = 1 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6) by lia.
    destruct Hc as [->|[->|[->|[->|[->| ->]]]]]; cbv; intros H; repeat (destruct H as [H|H]; [discriminate|]); exact H.
  - pose proof (LpN_lin n). rewrite blkN_D by lia. apply nb_cons; [discriminate|].
    replace (N.of_nat (S n) + j - 1) with (N.of_nat n + j) by lia. apply IH. lia.
Qed.
Lemma nbB_fam k c n j : (2 <= k)%nat -> 1 <= c -> c <= 3 -> j <= 2 -> j <> 2 -> N.of_nat n + c + j = 23 * LpN k + 7 ->
  nb (blkN n (LpN n - c)).
Proof.
  intros Hk Hc1 Hc3 Hj Hj2 E. pose proof (LpN_lin k) as Hl.
  replace n with ((n - (k + 3)) + S (S (S k)))%nat by lia.
  rewrite blk_tops by (try rewrite !LpN_S; lia). apply nb_repA.
  rewrite (blkN_B (S (S k))) by (rewrite !LpN_S; lia).
  rewrite (blkN_B (S k)) by (rewrite !LpN_S; lia).
  rewrite (blkN_C k) by (rewrite !LpN_S; lia).
  do 3 (apply nb_cons; [discriminate|]). rewrite !LpN_S.
  match goal with |- context [blkN k ?r] => replace r with (N.of_nat k + j) by lia end.
  apply nb_tail; lia.
Qed.
Lemma nbE_fam k c n j : (2 <= k)%nat -> 1 <= c -> c <= 3 -> j <= 6 -> j <> 2 -> N.of_nat n + c + j = 92 * LpN k + 30 ->
  nb (blkN n (LpN n - c)).
Proof.
  intros Hk Hc1 Hc3 Hj Hj2 E. pose proof (LpN_lin k) as Hl.
  replace n with ((n - (k + 4)) + S (S (S (S k))))%nat by lia.
  rewrite blk_tops by (try rewrite !LpN_S; lia). apply nb_repA.
  rewrite (blkN_B (S (S (S k)))) by (rewrite !LpN_S; lia).
  rewrite (blkN_B (S (S k))) by (rewrite !LpN_S; lia).
  rewrite (blkN_C (S k)) by (rewrite !LpN_S; lia).
  do 3 (apply nb_cons; [discriminate|]). rewrite !LpN_S.
  match goal with |- context [blkN (S k) ?r] => replace r with (N.of_nat (S k) + j) by lia end.
  apply nb_tail; lia.
Qed.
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
  apply (nbB_fam k 2 (P0K ka) 1); unfold P0K, lK; fold k; lia.
Qed.
Theorem debB_cK : debB (2 * PK ka + 3) = true.
Proof. apply debB_all. lia. Qed.
Theorem debc_cK : debc (2 * PK ka + 3) = 4%nat.
Proof.
  apply debc_blkN; [lia|].
  apply (nbE_fam k 2 (2 * PK ka + 3) 5); unfold PK, P0K, lK; fold k; lia.
Qed.
End Kappa.

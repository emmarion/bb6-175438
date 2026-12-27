(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List ZArith Lia.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c3_to_d28_climb c5_to_d20_phase d28_to_d44_partial d2_to_d9_t1.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3d20_noexit.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3c5_res lin3d14_kappa lin3d16_comp lin3d18_frame lin3d18_late
 lin3d18_even lin3d20_phase.
Definition C1at (D : list nat) : Prop :=
  exists h0 w0 y1 y2, D = 2 :: h0 :: dg (w0 ++ [y1; y2]) ++ [0] /\ h0 <= 1 /\
    Forall (fun y => bd y = false) (w0 ++ [y1]).
Lemma end_lo_pos X E a : roundT X t1 = Some (enc (2 :: E ++ [a; 0]), t1, 4) -> 1 <= a.
Proof.
  intro HR. destruct (Nat.eq_dec a 0) as [->|Ha]; [|lia]. exfalso.
  destruct (lin3d2_closure.rt_c4 X t1 _ t1 4 ltac:(right; reflexivity) HR ltac:(lia)) as (W & s & K' & EX & Hs & Hw & _ & _).
  pose proof (end_stack W _ Hs) as HF. pose proof (goodB_end W _ Hs) as HG.
  inversion HF as [|? ? _ HF1]; subst. inversion HF1 as [|? ? Hs2 HF2]; subst.
  assert (Ews : wstep (S s) [T1] = dt s ++ [T0]).
  { unfold wstep. cbn [tl0]. destruct s as [|s]; [lia|]. replace (S (S s) - 2) with s by lia.
    rewrite lin3d9_t1.dt_S, <- app_assoc. reflexivity. }
  cbn [walk] in Hw. replace (2 <=? S s) with true in Hw by (symmetry; apply Nat.leb_le; lia).
  cbn [andb nz] in Hw. rewrite Ews in Hw.
  destruct K' as [|t K''].
  - cbn [walk] in Hw. inversion Hw as [E1]. cbn in HG. destruct HG as [_ HG].
    destruct s as [|[|[|s]]]; try lia. cbn in E1. discriminate E1.
  - inversion HF2 as [|? ? Ht _]; subst.
    rewrite (lin3d9_t1.walk_cons_dt t K'' s [T0] Ht ltac:(lia)) in Hw.
    destruct (walk K'' (dt (t - 1))) as [P|] eqn:HP; [|discriminate]. cbn in Hw. inversion Hw as [E1]; clear Hw.
    assert (E2 : (P ++ dt (s - 1)) ++ [T0] = (enc (2 :: E) ++ [T0]) ++ [T0]).
    { rewrite <- app_assoc, E1. change (Tp :: T1 :: enc (E ++ [0; 0])) with (enc ((2 :: E) ++ [0; 0])).
      rewrite enc_app. cbn [enc dt app]. rewrite <- !app_assoc. reflexivity. }
    apply app_inj_tail in E2 as [E2 _].
    destruct (s - 1) as [|k] eqn:Hk; [lia|]. rewrite lin3d9_t1.dt_S, app_assoc in E2.
    apply app_inj_tail in E2 as [_ E3]. discriminate E3.
Qed.
Lemma mkp_hl y : mkp (phi_ y) (plo y) = y.
Proof. destruct y; reflexivity. Qed.
Lemma plo_bd y : bd y = false -> plo y <= 1.
Proof. destruct y; cbn; intro H; (discriminate || lia). Qed.
Lemma phi_le y : phi_ y <= 1.
Proof. destruct y; cbn; lia. Qed.
Lemma dg_snoc2 w0 y1 y2 : dg (w0 ++ [y1; y2]) = dg w0 ++ [phi_ y1; plo y1; phi_ y2; plo y2].
Proof. rewrite dg_app. cbn [dg]. rewrite !pdig_hl. reflexivity. Qed.
Lemma pdig_inj x y : pdig x = pdig y -> x = y.
Proof. destruct x, y; cbn; intro H; (reflexivity || discriminate). Qed.
Lemma dg_inj u : forall v, dg u = dg v -> u = v.
Proof.
  induction u as [|x u IH]; intros [|y v] H; cbn [dg] in H.
  - reflexivity.
  - rewrite pdig_hl in H. discriminate.
  - rewrite pdig_hl in H. discriminate.
  - rewrite !pdig_hl in H. inversion H as [[H1 H2 H3]].
    assert (E : pdig x = pdig y) by (rewrite !pdig_hl, H1, H2; reflexivity).
    rewrite (pdig_inj _ _ E), (IH v H3). reflexivity.
Qed.
Lemma dg_01' v : Forall (fun y => bd y = false) v -> Forall (fun d => d <= 1) (dg v).
Proof. intro H. apply dg_01. intros p Hp. rewrite Forall_forall in H. exact (H p Hp). Qed.
Lemma phiO_hw_blk P x : x <= 2 * Lp P -> exists h r, r < Lp P /\ phiO P x = 2 :: h :: dg (blk P r) ++ [0] /\
  ((x = 0 /\ h = 2) \/ (1 <= x <= Lp P /\ h = 1 /\ r = x - 1) \/ (Lp P < x /\ h = 0)).
Proof.
  intro Hx. pose proof (Lp_pos P). unfold phiO.
  destruct (Nat.eqb_spec x 0) as [->|H0]; [exists 2, (Lp P - 1); split; [lia|]; split; [reflexivity | left; auto]|].
  destruct (Nat.leb_spec x (Lp P)).
  - exists 1, (x - 1). split; [lia|]. split; [reflexivity|]. right; left. split; [lia|]. auto.
  - exists 0, (x - Lp P - 1). split; [lia|]. split; [reflexivity|]. right; right. split; [lia | reflexivity].
Qed.
Lemma regime_s_gt_P P s : 1 <= P -> s <= 2 * Lp P -> (Tthr P + 1 <= UO P t1 s)%Z -> P + 1 <= s.
Proof.
  intros HP Hs HT. destruct (Nat.le_gt_cases (P + 1) s) as [H|H]; [exact H|]. exfalso.
  pose proof (Lp_ge P). pose proof (UO_mono P s P ltac:(lia) ltac:(lia)) as Hm. rewrite (U_P P HP) in Hm.
  rewrite Tthr_U in HT. lia.
Qed.
Lemma UO_contact_prev P s : roundT (enc (phiO P s)) t1 = Some (enc (phiO P (s - 1)), t1, 4) ->
  UO P t1 (s - 1) = (UO P t1 s - 4)%Z.
Proof. intro HR. unfold UO. rewrite (Ul_round _ _ _ _ _ _ HR). reflexivity. Qed.
Theorem gap1_C1_reentry P s : 2 <= P -> 1 <= s <= 2 * Lp P -> (Tthr P + 1 <= UO P t1 s)%Z ->
  roundT (enc (phiO P s)) t1 = Some (enc (phiO P (s - 1)), t1, 4) -> C1at (phiO P (s - 1)) ->
  exists E a N s2 u, 1 <= a /\ phiO P (s - 1) = 2 :: E ++ [a; 0] /\ N <= P + 3 /\ 1 <= s2 <= 2 * Lp (S P) /\
    iterC N (enc (2 :: E ++ [a - 1; 2; 0; 0])) t1 = Some (enc (phiO (S P) s2), t1, u).
Proof.
  intros HP Hs HT HR (h0 & w0 & y1 & y2 & HD & Hh0 & Hbd).
  pose proof (regime_s_gt_P P s ltac:(lia) ltac:(lia) HT) as HsP.
  set (b1 := phi_ y1). set (c1 := plo y1). set (b2 := phi_ y2). set (c2 := plo y2).
  assert (Hc1 : c1 <= 1) by (apply plo_bd; rewrite Forall_forall in Hbd; apply Hbd; apply in_or_app; right; left; reflexivity).
  set (L := h0 :: dg w0).
  assert (HL : Forall (fun d => d <= 1) L).
  { constructor; [exact Hh0|]. apply dg_01'. apply Forall_app in Hbd. exact (proj1 Hbd). }
  set (E := L ++ [b1; c1; b2]).
  assert (HE : phiO P (s - 1) = 2 :: E ++ [c2; 0])
    by (rewrite HD, dg_snoc2; unfold E, L; cbn [app]; rewrite <- !app_assoc; reflexivity).
  assert (Ha : 1 <= c2) by (apply (end_lo_pos (enc (phiO P s)) E c2); rewrite <- HE; exact HR).
  assert (Hc2 : c2 <= 2) by (unfold c2; destruct y2; cbn; lia).
  destruct (phiO_hw_blk P (s - 1) ltac:(lia)) as (h & r & Hr & Hphi & Hcase).
  rewrite Hphi in HD. inversion HD as [[Hh Hw]]. subst h.
  apply app_inv_tail in Hw. apply dg_inj in Hw.
  assert (HnAB : ~ (b1 = 1 /\ c1 = 0 /\ b2 = 1 /\ c2 = 1)).
  { intros (E1 & E2 & E3 & E4). apply (blk_notAB P r w0 HP Hr). rewrite Hw.
    rewrite <- (mkp_hl y1), <- (mkp_hl y2). fold b1 c1 b2 c2. rewrite E1, E2, E3, E4. reflexivity. }
  destruct (phase_C1 L b1 c1 b2 c2 HL ltac:(apply phi_le) Hc1 ltac:(apply phi_le) ltac:(lia) HnAB)
    as (N1 & u1 & HN1 & HI1 & HV).
  set (t3 := t3of b1 c1 b2 c2) in *.
  assert (Hlen : length (w0 ++ t3) = S P).
  { pose proof (blk_len P r) as Hb. rewrite Hw, length_app in Hb. cbn [length] in Hb.
    rewrite length_app. unfold t3. rewrite t3of_len. lia. }
  assert (Hcond : h0 = 0 \/ (Z.of_nat (length (w0 ++ t3)) <= Vz (w0 ++ t3))%Z).
  { destruct Hcase as [(Hx & Hh) | [(Hx & Hh & Er) | (_ & Hh)]]; [lia | right | left; exact Hh].
    rewrite Hlen. subst r.
    pose proof (Vz_app_same w0 t3 [y1; y2; pC] ltac:(unfold t3; rewrite t3of_len; reflexivity)) as Hd.
    rewrite <- (mkp_hl y1), <- (mkp_hl y2) in Hd at 2. fold b1 c1 b2 c2 in Hd.
    replace (w0 ++ [y1; y2; pC]) with (blk P (s - 1 - 1) ++ [pC]) in Hd by (rewrite Hw, <- app_assoc; reflexivity).
    rewrite (Vz_late_snoc P (s - 1) pC Hx) in Hd. pose proof (U_low P (s - 1) Hx) as HU.
    pose proof (UO_contact_prev P s HR) as HU1. rewrite Tthr_U in HT. unfold lin3d14_kappa.e in HT.
    cbn [baseZ] in Hd. lia. }
  destruct (odd_entry_t1 h0 (w0 ++ t3) Hh0 Hcond) as (s2 & u2 & Hs2 & HI2). rewrite Hlen in Hs2, HI2.
  exists E, c2, (N1 + S P), s2, (u1 + u2). split; [exact Ha|]. split; [exact HE|]. split; [lia|]. split; [exact Hs2|].
  assert (E1 : 2 :: E ++ [c2 - 1; 2; 0; 0] = 2 :: L ++ [b1; c1; b2; c2 - 1; 2; 0; 0])
    by (unfold E; rewrite <- app_assoc; reflexivity).
  assert (E2 : 2 :: L ++ dg t3 ++ [0] = 2 :: h0 :: dg (w0 ++ t3) ++ [0])
    by (unfold L; rewrite dg_app; cbn [app]; rewrite <- app_assoc; reflexivity).
  rewrite E1. rewrite E2 in HI1. exact (iterC_add _ _ _ _ _ _ _ _ _ _ HI1 HI2).
Qed.
End lin3d20_noexit.

Module lin3d20_eA.
Import lin3t_round lin3k_phi lin3b1_jump lin3c5_res lin3d14_kappa lin3d16_epk lin3d16_seeds lin3d18_frame lin3d18_late lin3d18_even lin3d20_noexit.
Lemma Lp_shift j q : Lp q + 4 * j <= Lp (j + q).
Proof.
  induction j as [|j IH]; [cbn; lia|]. replace (S j + q) with (S (j + q)) by lia. cbn [Lp].
  pose proof (Lp_pos (j + q)). lia.
Qed.
Theorem blk_Drun j : forall q rho, rho < Lp q -> blk (j + q) (j + rho) = repeat pD j ++ blk q rho.
Proof.
  induction j as [|j IH]; intros q rho Hr; [reflexivity|].
  replace (S j + q) with (S (j + q)) by lia. pose proof (Lp_shift j q).
  rewrite (blkS_D (j + q) (S j + rho)) by lia. replace (S j + rho - 1) with (j + rho) by lia.
  rewrite (IH q rho Hr). reflexivity.
Qed.
Fixpoint cv (j : nat) : nat := match j with O => 1 | S j' => Lp (S j') + 1 + cv j' end.
Lemma cv_Z j : 3 * cv j + 2 = Lp (S j) + 2 * j.
Proof. induction j as [|j IH]; [reflexivity|]. cbn [cv]. change (Lp (S (S j))) with (4 * Lp (S j) + 1). lia. Qed.
Lemma cv_lt j : cv j + 2 < Lp (S j).
Proof. pose proof (cv_Z j). pose proof (Lp_ge4 (S j)). lia. Qed.
Lemma blk_cv j : blk (S j) (cv j) = repeat pC j ++ [pD].
Proof.
  induction j as [|j IH]; [reflexivity|]. cbn [cv]. pose proof (cv_lt j).
  rewrite (blkS_C (S j)) by lia. replace (Lp (S j) + 1 + cv j - Lp (S j) - 1) with (cv j) by lia.
  rewrite IH. reflexivity.
Qed.
Lemma blk_cv1 j : blk (S j) (cv j + 1) = repeat pC (S j).
Proof.
  induction j as [|j IH]; [reflexivity|]. cbn [cv]. pose proof (cv_lt j).
  rewrite (blkS_C (S j)) by lia. replace (Lp (S j) + 1 + cv j + 1 - Lp (S j) - 1) with (cv j + 1) by lia.
  rewrite IH. reflexivity.
Qed.
Definition rhoA (n' : nat) : nat := 3 * Lp (S n') + 2 + cv n'.
Lemma rhoA_lt n' : rhoA n' + 1 < Lp (S (S n')).
Proof. unfold rhoA. pose proof (cv_lt n'). change (Lp (S (S n'))) with (4 * Lp (S n') + 1). lia. Qed.
Lemma blk_rhoA n' : blk (S (S n')) (rhoA n') = pA :: repeat pC n' ++ [pD].
Proof. unfold rhoA. rewrite blkS_A by lia. replace (3 * Lp (S n') + 2 + cv n' - 3 * Lp (S n') - 2) with (cv n') by lia.
  rewrite blk_cv. reflexivity. Qed.
Lemma blk_rhoA1 n' : blk (S (S n')) (rhoA n' + 1) = pA :: repeat pC (S n').
Proof. unfold rhoA. rewrite blkS_A by lia. replace (3 * Lp (S n') + 2 + cv n' + 1 - 3 * Lp (S n') - 2) with (cv n' + 1) by lia.
  rewrite blk_cv1. reflexivity. Qed.
Definition sA (n : nat) : nat :=
  match n with O => 18 | S n' => (pk n - S (S n')) + rhoA n' + 2 end.
Lemma pk_S n' : pk (S n') = 46 * Lp n' + 13.
Proof. reflexivity. Qed.
Lemma pk_ge n : 13 <= pk n.
Proof. destruct n; cbn [pk]; [lia|]. pose proof (Lp_pos n). lia. Qed.
Lemma sA_range n : 2 <= sA n /\ sA n <= Lp (pk n).
Proof.
  destruct n as [|n'].
  - split; [cbn; lia|]. cbn [sA pk]. pose proof (Lp_ge4 13). lia.
  - cbn [sA]. pose proof (rhoA_lt n') as Hr. rewrite pk_S. pose proof (Lp_pos n').
    split; [lia|].
    pose proof (Lp_shift (46 * Lp n' + 13 - S (S n')) (S (S n'))) as Hs.
    assert (Hq : S (S n') <= 46 * Lp n' + 13) by (pose proof (Lp_ge4 n'); lia).
    replace (46 * Lp n' + 13 - S (S n') + S (S n')) with (46 * Lp n' + 13) in Hs by lia. lia.
Qed.
Lemma q_le n' : S (S n') <= pk (S n').
Proof. rewrite pk_S. pose proof (Lp_ge4 n'). lia. Qed.
Theorem blk_eA_X n' : blk (pk (S n')) (sA (S n') - 1) = repeat pD (pk (S n') - S (S n')) ++ pA :: repeat pC (S n').
Proof.
  pose proof (q_le n'). cbn [sA].
  replace (pk (S n') - S (S n') + rhoA n' + 2 - 1) with ((pk (S n') - S (S n')) + (rhoA n' + 1)) by lia.
  replace (pk (S n')) with ((pk (S n') - S (S n')) + S (S n')) at 1 by lia.
  rewrite blk_Drun by (pose proof (rhoA_lt n'); lia). rewrite blk_rhoA1. reflexivity.
Qed.
Theorem blk_eA_R n' : blk (pk (S n')) (sA (S n') - 2) = repeat pD (pk (S n') - S (S n')) ++ pA :: repeat pC n' ++ [pD].
Proof.
  pose proof (q_le n'). cbn [sA].
  replace (pk (S n') - S (S n') + rhoA n' + 2 - 2) with ((pk (S n') - S (S n')) + rhoA n') by lia.
  replace (pk (S n')) with ((pk (S n') - S (S n')) + S (S n')) at 1 by lia.
  rewrite blk_Drun by (pose proof (rhoA_lt n'); lia). rewrite blk_rhoA. reflexivity.
Qed.
Theorem blk_eA1_X : blk 13 17 = repeat pD 11 ++ [pC; pDp].
Proof. change (blk 13 17) with (blk (11 + 2) (11 + 6)). rewrite blk_Drun by (cbn; lia). reflexivity. Qed.
Theorem blk_eA1_R : blk 13 16 = repeat pD 12 ++ [pB].
Proof. change (blk 13 16) with (blk (11 + 2) (11 + 5)). rewrite blk_Drun by (cbn; lia). reflexivity. Qed.
Lemma dsum_repC k : dsum (dg (repeat pC k)) = 0.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat dg pdig app dsum]. exact IH. Qed.
Lemma UO_head1 P s : 1 <= s <= Lp P ->
  (UO P t1 s = 3 * Z.of_nat s + 1 + Z.of_nat (SW P) - Z.of_nat (dsum (dg (blk P (s - 1)))))%Z.
Proof. exact (U_low P s). Qed.
Theorem U_eA n : (UO (pk n) t1 (sA n) = 1 - eAk n)%Z /\ (UO (pk n) t1 (sA n - 1) = UO (pk n) t1 (sA n) - 4)%Z.
Proof.
  destruct (sA_range n) as [H1 H2].
  rewrite (UO_head1 (pk n) (sA n)) by lia. rewrite (UO_head1 (pk n) (sA n - 1)) by lia.
  pose proof (e_pkn n) as He. unfold lin3d14_kappa.e in He.
  destruct n as [|n'].
  - cbn [Nat.eqb] in He. cbn [sA pk] in *. replace (18 - 1) with 17 by reflexivity. replace (17 - 1) with 16 by reflexivity.
    rewrite blk_eA1_X, blk_eA1_R. destruct level1 as (_ & _ & HA & _). rewrite HA. cbn [pk] in He.
    rewrite !dsum_dg_app, !dsum_rep_pD. cbn [dg pdig app dsum]. lia.
  - cbn [Nat.eqb] in He. replace (sA (S n') - 1 - 1) with (sA (S n') - 2) by lia.
    rewrite blk_eA_X, blk_eA_R. rewrite !dsum_dg_app, !dsum_rep_pD. cbn [dg app dsum pdig].
    rewrite !dsum_dg_app, ?dsum_repC. cbn [dg pdig app dsum]. rewrite ?dsum_repC.
    pose proof (level_closed n') as L. cbn zeta in L. destruct L as (_ & _ & _ & HA & _). rewrite HA.
    pose proof (q_le n') as Hq. pose proof (cv_Z n') as Hc. pose proof (rhoA_lt n').
    unfold sA, rhoA in *. rewrite pk_S in *. change (Lp (S n')) with (4 * Lp n' + 1) in *. lia.
Qed.
Theorem contact_unique P s s' : 1 <= s -> 1 <= s' -> s <= 2 * Lp P -> s' <= 2 * Lp P ->
  UO P t1 s = UO P t1 s' -> (UO P t1 (s - 1) < UO P t1 s)%Z -> (UO P t1 (s' - 1) < UO P t1 s')%Z -> s = s'.
Proof.
  intros H1 H2 H3 H4 HE Hs Hs'.
  destruct (Nat.lt_total s s') as [Hlt | [Heq | Hgt]]; [| exact Heq |].
  - pose proof (UO_mono P s (s' - 1) ltac:(lia) ltac:(lia)). lia.
  - pose proof (UO_mono P s' (s - 1) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma Forall_nobd_D j l : Forall (fun y => bd y = false) l -> Forall (fun y => bd y = false) (repeat pD j ++ l).
Proof. intro H. apply Forall_app. split; [apply Forall_forall; intros x Hx; apply repeat_spec in Hx; subst; reflexivity | exact H]. Qed.
Lemma Forall_nobd_C k : Forall (fun y => bd y = false) (repeat pC k).
Proof. apply Forall_forall; intros x Hx; apply repeat_spec in Hx; subst; reflexivity. Qed.
Theorem C1_at_sA n : C1at (phiO (pk n) (sA n - 1)).
Proof.
  destruct (sA_range n) as [H1 H2]. unfold phiO.
  replace (sA n - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (sA n - 1 <=? Lp (pk n)) with true by (symmetry; apply Nat.leb_le; lia).
  replace (sA n - 1 - 1) with (sA n - 2) by lia.
  destruct n as [|n'].
  - cbn [sA pk]. change (18 - 2) with 16. rewrite blk_eA1_R.
    exists 1, (repeat pD 11), pD, pB. split; [reflexivity|]. split; [lia|].
    change (repeat pD 11 ++ [pD]) with (repeat pD 11 ++ [pD]). apply Forall_nobd_D. repeat constructor.
  - rewrite blk_eA_R.
    destruct (exists_last (l := pA :: repeat pC n') ltac:(discriminate)) as (w1 & y1 & Ew).
    exists 1, (repeat pD (pk (S n') - S (S n')) ++ w1), y1, pD. split.
    + rewrite <- !app_assoc. cbn [app]. f_equal. f_equal. f_equal. f_equal.
      change (pA :: repeat pC n' ++ [pD]) with ((pA :: repeat pC n') ++ [pD]). rewrite Ew, <- app_assoc. reflexivity.
    + split; [lia|]. rewrite <- app_assoc, <- Ew. apply Forall_nobd_D. constructor; [reflexivity | apply Forall_nobd_C].
Qed.
End lin3d20_eA.

Module lin3d32_rho.
Import lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d18_frame lin3d18_comp lin3d18_late lin3d18_even lin3d20_eA lin3d28_climb.
Fixpoint rhoT (w : list ps) : option (Z * Z) :=
  match w with
  | [] => Some (0%Z, 1%Z)
  | x :: w' =>
      match rhoT w' with
      | None => None
      | Some (r, l) =>
          let l' := (4 * l + 1)%Z in
          match x with
          | pD => Some ((1 + r)%Z, l')
          | pC => Some ((l + 1 + r)%Z, l')
          | pB => Some ((2 * l + 2 + r)%Z, l')
          | pA => if (r + 2 <=? l)%Z then Some ((3 * l + 2 + r)%Z, l') else None
          | pDp => if (r =? l - 1)%Z then Some (0%Z, l') else None
          | pBp => if (r =? l - 1)%Z then Some ((2 * l + 1)%Z, l') else None
          end
      end
  end.
Lemma rhoT_cons x w : rhoT (x :: w) =
  match rhoT w with
  | None => None
  | Some (r, l) =>
      let l' := (4 * l + 1)%Z in
      match x with
      | pD => Some ((1 + r)%Z, l')
      | pC => Some ((l + 1 + r)%Z, l')
      | pB => Some ((2 * l + 2 + r)%Z, l')
      | pA => if (r + 2 <=? l)%Z then Some ((3 * l + 2 + r)%Z, l') else None
      | pDp => if (r =? l - 1)%Z then Some (0%Z, l') else None
      | pBp => if (r =? l - 1)%Z then Some ((2 * l + 1)%Z, l') else None
      end
  end.
Proof. reflexivity. Qed.
Ltac getrl H r l :=
  cbv zeta in H;
  let E1 := fresh in let E2 := fresh in
  pose proof (f_equal (fun o => match o with Some p => fst p | None => 0%Z end) H) as E1;
  pose proof (f_equal (fun o => match o with Some p => snd p | None => 0%Z end) H) as E2;
  cbv beta iota delta [fst snd] in E1, E2; clear H; subst r l.
Theorem rhoT_spec : forall w r l, rhoT w = Some (r, l) ->
  l = Z.of_nat (Lp (length w)) /\ (0 <= r < l)%Z /\ blk (length w) (Z.to_nat r) = w.
Proof.
  induction w as [|x w IH]; intros r l H.
  - cbn in H. getrl H r l. cbn. split; [reflexivity|]. split; [lia|reflexivity].
  - rewrite rhoT_cons in H. destruct (rhoT w) as [[r' l']|] eqn:Hw; [|discriminate].
    destruct (IH r' l' eq_refl) as (Hl & Hr & Hb).
    change (length (x :: w)) with (S (length w)). change (Lp (S (length w))) with (4 * Lp (length w) + 1).
    pose proof (Lp_pos (length w)) as Hp.
    destruct x.
    + destruct (Z.leb_spec (r' + 2) l') as [Ha|Ha]; [|discriminate]. getrl H r l.
      split; [lia|]. split; [lia|].
      rewrite blkS_A by lia. f_equal. transitivity (blk (length w) (Z.to_nat r')); [f_equal; lia | exact Hb].
    + getrl H r l. split; [lia|]. split; [lia|].
      rewrite blkS_B by lia. f_equal. transitivity (blk (length w) (Z.to_nat r')); [f_equal; lia | exact Hb].
    + destruct (Z.eqb_spec r' (l' - 1)) as [Ha|Ha]; [|discriminate]. getrl H r l.
      split; [lia|]. split; [lia|].
      rewrite blkS_b by lia. f_equal. transitivity (blk (length w) (Z.to_nat r')); [f_equal; lia | exact Hb].
    + getrl H r l. split; [lia|]. split; [lia|].
      rewrite blkS_C by lia. f_equal. transitivity (blk (length w) (Z.to_nat r')); [f_equal; lia | exact Hb].
    + getrl H r l. split; [lia|]. split; [lia|].
      rewrite blkS_D by lia. f_equal. transitivity (blk (length w) (Z.to_nat r')); [f_equal; lia | exact Hb].
    + destruct (Z.eqb_spec r' (l' - 1)) as [Ha|Ha]; [|discriminate]. getrl H r l.
      split; [lia|]. split; [lia|].
      replace (Z.to_nat 0) with 0 by reflexivity. rewrite blkS_0. f_equal. transitivity (blk (length w) (Z.to_nat r')); [f_equal; lia | exact Hb].
Qed.
Definition sOf (P h : nat) (r : Z) : nat := if h =? 1 then Z.to_nat r + 1 else Z.to_nat r + Lp P + 1.
Lemma phiO_sOf P h w r l : rhoT w = Some (r, l) -> length w = P -> h <= 1 ->
  1 <= sOf P h r <= 2 * Lp P /\ phiO P (sOf P h r) = 2 :: h :: dg w ++ [0].
Proof.
  intros H HL Hh. destruct (rhoT_spec w r l H) as (Hl & Hr & Hb). rewrite HL in Hl, Hb.
  unfold sOf, phiO. destruct (Nat.eqb_spec h 1) as [->|Hh1].
  - split; [lia|]. replace (Z.to_nat r + 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (Z.to_nat r + 1 <=? Lp P) with true by (symmetry; apply Nat.leb_le; lia).
    replace (Z.to_nat r + 1 - 1) with (Z.to_nat r) by lia. rewrite Hb. reflexivity.
  - assert (h = 0) by lia. subst h. split; [lia|].
    replace (Z.to_nat r + Lp P + 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (Z.to_nat r + Lp P + 1 <=? Lp P) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (Z.to_nat r + Lp P + 1 - Lp P - 1) with (Z.to_nat r) by lia. rewrite Hb. reflexivity.
Qed.
Definition c1 (P : nat) : Z := UO P t1 (S P).
Lemma dsum_phiO_SP P : dsum (phiO P (S P)) = 3 + P.
Proof.
  pose proof (Lp_ge P). unfold phiO. replace (S P =? 0) with false by reflexivity.
  replace (S P <=? Lp P) with true by (symmetry; apply Nat.leb_le; lia).
  replace (S P - 1) with P by lia. rewrite blk_full.
  cbn [dsum]. rewrite dsum_app, dsum_rep_pD. cbn [dsum]. lia.
Qed.
Definition Ud (P h : nat) (w : list ps) (r l : Z) : Z :=
  (3 * r + (if Nat.eqb h 0 then 3 * l else 0) - 2 * Z.of_nat P + 1 - Z.of_nat h - Z.of_nat (dsum (dg w)))%Z.
Theorem Ud_formula P h w r l : rhoT w = Some (r, l) -> length w = P -> h <= 1 ->
  (UO P t1 (sOf P h r) - c1 P = Ud P h w r l)%Z.
Proof.
  intros H HL Hh. destruct (phiO_sOf P h w r l H HL Hh) as (Hs & HX).
  destruct (rhoT_spec w r l H) as (Hl & Hr & _). rewrite HL in Hl.
  pose proof (Lp_ge P) as HLp. unfold c1.
  rewrite (UO_formula P (sOf P h r)) by lia. rewrite (UO_formula P (S P)) by lia.
  rewrite dsum_phiO_SP, HX. cbn [dsum]. rewrite dsum_app. cbn [dsum].
  unfold Ud, sOf. destruct (Nat.eqb_spec h 1) as [->|Hh1].
  - cbn [Nat.eqb]. lia.
  - assert (h = 0) by lia. subst h. cbn [Nat.eqb]. lia.
Qed.
Definition hasBp (w : list ps) : bool := existsb (fun x => match x with pBp => true | _ => false end) w.
Lemma hasBp_false w : hasBp w = false -> ~ In pBp w.
Proof.
  unfold hasBp. intros H Hi.
  assert (E : existsb (fun x => match x with pBp => true | _ => false end) w = true)
    by (apply existsb_exists; exists pBp; split; [exact Hi | reflexivity]).
  rewrite H in E. discriminate.
Qed.
Lemma rnd_end w : ~ In pBp w -> snd (rnd w) = true.
Proof.
  intro Hb. pose proof (rndc_carry w Hb) as Hc. unfold rnd.
  destruct (rndc false w) as [[w1 c1'] e1]. destruct (rndc true w) as [[w2 c2] e2]. destruct Hc as [He _].
  exact He.
Qed.
Lemma end_round P s h w : phiO P s = 2 :: h :: dg w ++ [0] -> h <= 1 -> 1 <= s <= 2 * Lp P -> ~ In pBp w ->
  roundT (enc (phiO P s)) t1 = Some (enc (phiO P (s - 1)), t1, 4).
Proof.
  intros HX Hh Hs Hb.
  destruct (conjO P s t1 (or_intror eq_refl) Hs) as [c Hc].
  pose proof (bridge [h] w t1 ltac:(constructor; [lia | constructor]) (or_intror eq_refl)) as HB.
  pose proof (rnd_end w Hb) as He.
  destruct (rnd w) as [[w' c'] e'] eqn:Er. cbn [snd] in He. subst e'.
  cbn [app] in HB. rewrite <- HX in HB. rewrite HB in Hc. inversion Hc; subst. rewrite HB. reflexivity.
Qed.
Lemma contact_g0 P s h w : phiO P s = 2 :: h :: dg w ++ [0] -> h <= 1 ->
  mk1 (enc (phiO P s)) 0 =
  let '(w', c, e) := rnd (w ++ [pC]) in Some (enc (addLast c [2; h] ++ dg w' ++ [0]), t1, if e then 4 else 0).
Proof.
  intros HX Hh. cbn [mk1]. rewrite HX, <- enc_X00.
  pose proof (bridge [h] (w ++ [pC]) t1 ltac:(constructor; [lia | constructor]) (or_intror eq_refl)) as HB.
  cbn [app] in HB. exact HB.
Qed.
Lemma contact_g2 P s h w : phiO P s = 2 :: h :: dg w ++ [0] -> h <= 1 ->
  roundT (enc (phiO P s)) t1 = Some (enc (phiO P (s - 1)), t1, 4) ->
  mk1 (enc (phiO P s)) 2 =
  let '(w', c, e) := rnd (w ++ [pDp]) in Some (enc (addLast c [2; h] ++ dg w' ++ [0]), t1, if e then 4 else 0).
Proof.
  intros HX Hh HR. destruct (contact_end P s _ _ HR ltac:(lia)) as (W & K & HW & HsW).
  cbn [mk1]. rewrite HX in HW |- *.
  pose proof (lin3c3_train.t1_g2_pair [h] w W (2 :: K) ltac:(cbn [app]; exact HW) HsW) as E2.
  cbn [app] in E2. rewrite E2.
  pose proof (bridge [h] (w ++ [pDp]) t1 ltac:(constructor; [lia | constructor]) (or_intror eq_refl)) as HB.
  cbn [app] in HB. exact HB.
Qed.
Definition contactChk (P : nat) (f : Z) (h : nat) (w : list ps) : bool :=
  match rhoT w with
  | None => false
  | Some (r, l) =>
      (length w =? P) && (h <=? 1) && negb (hasBp w) &&
      ((Ud P h w r l + f =? 0)%Z || (Ud P h w r l + f =? 2)%Z)
  end.
Definition gapOf (P : nat) (f : Z) (h : nat) (w : list ps) : nat :=
  match rhoT w with None => 0 | Some (r, l) => Z.to_nat (Ud P h w r l + f) end.
Definition outW (h : nat) (w : list ps) (g : nat) : option (nat * list ps) :=
  let '(w', c, e) := rnd (w ++ [if g =? 0 then pC else pDp]) in
  let h' := if c then S h else h in
  match andb e (Nat.leb h' 1), rhoT w' with
  | true, Some _ => Some (h', w')
  | _, _ => None
  end.
Lemma addLast_2h c h : addLast c [2; h] = [2; if c then S h else h].
Proof. destruct c; reflexivity. Qed.
Theorem contact_is_cand P e h w s : contactChk P (e + c1 P) h w = true ->
  1 <= s <= 2 * Lp P -> (0 <= UO P t1 s + e < 4)%Z ->
  roundT (enc (phiO P s)) t1 = Some (enc (phiO P (s - 1)), t1, 4) ->
  exists r l, rhoT w = Some (r, l) /\ s = sOf P h r /\ phiO P s = 2 :: h :: dg w ++ [0] /\
    Z.of_nat (gapOf P (e + c1 P) h w) = (UO P t1 s + e)%Z.
Proof.
  intros HC Hs HU HR. unfold contactChk in HC. destruct (rhoT w) as [[r l]|] eqn:Hw; [|discriminate].
  apply andb_prop in HC as [HC Hg]. apply andb_prop in HC as [HC Hb]. apply andb_prop in HC as [HL Hh].
  apply Nat.eqb_eq in HL. apply Nat.leb_le in Hh. apply Bool.negb_true_iff in Hb. apply hasBp_false in Hb.
  destruct (phiO_sOf P h w r l Hw HL Hh) as (Hs' & HX).
  pose proof (Ud_formula P h w r l Hw HL Hh) as HUd.
  assert (HR' := end_round P (sOf P h r) h w HX Hh Hs' Hb).
  destruct (Ul_phiO_mod4 P t1 s (or_intror eq_refl) ltac:(lia)) as [k1 Hk1].
  destruct (Ul_phiO_mod4 P t1 (sOf P h r) (or_intror eq_refl) ltac:(lia)) as [k2 Hk2].
  assert (EU : UO P t1 s = UO P t1 (sOf P h r)).
  { apply Bool.orb_true_iff in Hg as [Hg|Hg]; apply Z.eqb_eq in Hg; lia. }
  assert (Hd1 : (UO P t1 (s - 1) < UO P t1 s)%Z) by (unfold UO; rewrite (Ul_round _ _ _ _ _ _ HR); lia).
  assert (Hd2 : (UO P t1 (sOf P h r - 1) < UO P t1 (sOf P h r))%Z)
    by (unfold UO; rewrite (Ul_round _ _ _ _ _ _ HR'); lia).
  pose proof (contact_unique P s (sOf P h r) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) EU Hd1 Hd2) as Es.
  exists r, l. split; [reflexivity|]. split; [exact Es|]. split; [rewrite Es; exact HX|].
  unfold gapOf. rewrite Hw. rewrite Z2Nat.id by (apply Bool.orb_true_iff in Hg as [Hg|Hg]; apply Z.eqb_eq in Hg; lia).
  rewrite Es. lia.
Qed.
Theorem canonC_chk P e h w h' w' : contactChk P (e + c1 P) h w = true ->
  outW h w (gapOf P (e + c1 P) h w) = Some (h', w') -> CanonC P e.
Proof.
  intros HC HO s Hs HU HR.
  destruct (contact_is_cand P e h w s HC Hs HU HR) as (r & l & Hw & Es & HX & Hg).
  assert (Hh : h <= 1).
  { unfold contactChk in HC. rewrite Hw in HC. apply andb_prop in HC as [HC _]. apply andb_prop in HC as [HC _].
    apply andb_prop in HC as [_ Hh]. apply Nat.leb_le in Hh. exact Hh. }
  assert (HL : length w = P).
  { unfold contactChk in HC. rewrite Hw in HC. apply andb_prop in HC as [HC _]. apply andb_prop in HC as [HC _].
    apply andb_prop in HC as [HL _]. apply Nat.eqb_eq in HL. exact HL. }
  assert (Hg02 : gapOf P (e + c1 P) h w = 0 \/ gapOf P (e + c1 P) h w = 2).
  { unfold contactChk in HC. rewrite Hw in HC. apply andb_prop in HC as [_ Hg2]. unfold gapOf. rewrite Hw.
    apply Bool.orb_true_iff in Hg2 as [Hg2|Hg2]; apply Z.eqb_eq in Hg2; rewrite Hg2; [left|right]; reflexivity. }
  replace (Z.to_nat (UO P t1 s + e)) with (gapOf P (e + c1 P) h w) by lia.
  unfold outW in HO.
  assert (HM : mk1 (enc (phiO P s)) (gapOf P (e + c1 P) h w) =
    let '(w2, c, e2) := rnd (w ++ [if gapOf P (e + c1 P) h w =? 0 then pC else pDp]) in
      Some (enc (addLast c [2; h] ++ dg w2 ++ [0]), t1, if e2 then 4 else 0)).
  { destruct Hg02 as [E|E]; rewrite E; cbn [Nat.eqb].
    - exact (contact_g0 P s h w HX Hh).
    - exact (contact_g2 P s h w HX Hh HR). }
  rewrite HM. destruct (rnd (w ++ [if gapOf P (e + c1 P) h w =? 0 then pC else pDp])) as [[w2 c] e2] eqn:Er.
  destruct e2; [|discriminate]. cbn [andb] in HO.
  destruct (Nat.leb_spec (if c then S h else h) 1) as [Hh2|Hh2]; [|discriminate].
  destruct (rhoT w2) as [[r2 l2]|] eqn:Hw2; [|discriminate]. inversion HO; subst h' w'.
  assert (HL2 : length w2 = S P).
  { pose proof (rhoT_spec w2 r2 l2 Hw2) as (_ & _ & Hb2).
    assert (Hlen : length (fst (fst (rnd (w ++ [if gapOf P (e + c1 P) h w =? 0 then pC else pDp])))) =
                   length (w ++ [if gapOf P (e + c1 P) h w =? 0 then pC else pDp])).
    { clear. generalize (w ++ [if gapOf P (e + c1 P) h w =? 0 then pC else pDp]). intro v. unfold rnd.
      generalize true. induction v as [|x v IH]; intro cin; [reflexivity|].
      destruct x; cbn [rndc]; try (destruct (rndc cin v) as [[? ?] ?] eqn:E; cbn [fst length];
        specialize (IH cin); rewrite E in IH; cbn [fst] in IH; rewrite IH; reflexivity).
      reflexivity. }
    rewrite Er in Hlen. cbn [fst] in Hlen. rewrite Hlen, length_app, HL. cbn. lia. }
  destruct (phiO_sOf (S P) (if c then S h else h) w2 r2 l2 Hw2 HL2 Hh2) as (Hs2 & HX2).
  exists (sOf (S P) (if c then S h else h) r2). split; [lia|].
  rewrite HX2, addLast_2h. reflexivity.
Qed.
End lin3d32_rho.

Module lin3d32_climb.
Import lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa lin3d18_frame lin3d18_late lin3d28_climb lin3d32_rho.
Lemma c1_formula P : 1 <= P -> c1 P = (2 * Z.of_nat P + Z.of_nat (SW P) + 4)%Z.
Proof. intro HP. unfold c1. rewrite (U_P1 P HP), (U_P P HP). unfold e. lia. Qed.
Lemma c1_ge P : 1 <= P -> (2 * Z.of_nat P + 4 <= c1 P)%Z.
Proof. intro HP. rewrite (c1_formula P HP). lia. Qed.
Lemma c1_mod4 P : (c1 P mod 4 = 0)%Z.
Proof.
  pose proof (Lp_ge P). destruct (Ul_phiO_mod4 P t1 (S P) (or_intror eq_refl) ltac:(lia)) as [k Hk].
  unfold c1. rewrite Hk. rewrite Z.mul_comm, Z_mod_mult. reflexivity.
Qed.
Theorem beta_c1 P : 1 <= P -> beta (FO P t1) = (c1 (S P) - 4 * c1 P + 4)%Z.
Proof.
  intro HP. rewrite (beta_FO P t1 (or_intror eq_refl)), (c1_formula P HP), (c1_formula (S P) ltac:(lia)).
  rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul, !Nat2Z.inj_succ. lia.
Qed.
Theorem cstep_f P (e : Z) H : 1 <= P -> (cstep P e H + c1 (S P) = 4 * (e + c1 P) + Z.of_nat H - 4)%Z.
Proof. intro HP. unfold cstep. rewrite (beta_c1 P HP). lia. Qed.
Fixpoint hc (q : nat) : list nat := match q with O => [6 * Lp 0] | S q' => 6 * Lp (S q') :: hc q' end.
Lemma hc_len q : length (hc q) = S q.
Proof. induction q; cbn [hc length]; lia. Qed.
Lemma six_Lp j : (Z.of_nat (6 * Lp j) = 2 * 4 ^ Z.of_nat (S j) - 2)%Z.
Proof. pose proof (Lp_Z j). lia. Qed.
Lemma clast_cons P (e : Z) H Hs : clast P e (H :: Hs) = clast (S P) (cstep P e H) Hs.
Proof. reflexivity. Qed.
Theorem clast_mod4 q : forall P (e : Z), 1 <= P -> (clast P e (hc q) mod 4 = 2)%Z.
Proof.
  induction q as [|q IH]; intros P e HP.
  - cbn [hc]. rewrite clast_cons. cbn [clast]. pose proof (cstep_f P e (6 * Lp 0) HP) as E.
    change (Lp 0) with 1 in *. pose proof (c1_mod4 (S P)) as M. pose proof (c1_mod4 P) as M0.
    apply Z.mod_divide in M; [|lia]. destruct M as [m Hm].
    apply Z.mod_divide in M0; [|lia]. destruct M0 as [m0 Hm0].
    symmetry. apply Z.mod_unique with (q := (e + 4 * m0 - m)%Z); [left; lia|]. change (Z.of_nat (6 * 1)) with 6%Z in E. lia.
  - change (hc (S q)) with (6 * Lp (S q) :: hc q). rewrite clast_cons. apply IH. lia.
Qed.
Fixpoint digsZ (n : nat) (V : Z) (acc : list nat) : option (list nat) :=
  match n with
  | O => if (V =? 0)%Z then Some acc else None
  | S n' => digsZ n' (Z.shiftr V 2) (Z.to_nat (Z.land V 3) :: acc)
  end.
Definition letter (d : nat) : ps := match d with 0 => pD | 1 => pC | 2 => pB | _ => pA end.
Definition cand (P : nat) (f : Z) : list (nat * list ps) :=
  let V := ((f mod 4 - f) / 4)%Z in
  (match digsZ (S P) V [] with Some (d :: ds) => if d <=? 1 then [(1 - d, map letter ds)] else [] | _ => [] end) ++
  (match digsZ (S P) (V + 1) [] with
   | Some (d :: ds) => if d <=? 1 then [(1 - d, removelast (map letter ds) ++ [pDp])] else []
   | _ => [] end).
Fixpoint firstOK (P : nat) (f : Z) (cs : list (nat * list ps)) : option (nat * list ps) :=
  match cs with
  | [] => None
  | (h, w) :: cs' =>
      if contactChk P f h w then
        match outW h w (gapOf P f h w) with Some o => Some o | None => firstOK P f cs' end
      else firstOK P f cs'
  end.
Lemma firstOK_sound P f cs o : firstOK P f cs = Some o ->
  exists h w, contactChk P f h w = true /\ outW h w (gapOf P f h w) = Some o.
Proof.
  induction cs as [|[h w] cs IH]; cbn [firstOK]; [discriminate|].
  destruct (contactChk P f h w) eqn:Ec; [|exact IH].
  destruct (outW h w (gapOf P f h w)) eqn:Eo; [|exact IH].
  intro E. inversion E; subst. exists h, w. auto.
Qed.
Fixpoint climbChk (P : nat) (f : Z) (Hz : list Z) (o : nat * list ps) : option (nat * Z * (nat * list ps)) :=
  match Hz with
  | [] => Some (P, f, o)
  | H :: Hz' =>
      if andb (andb (Z.leb f 2) (Z.even f)) (Z.leb 4 H) then
        match firstOK P f (cand P f) with
        | None => None
        | Some o' => climbChk (S P) (4 * f + H - 4) Hz' o'
        end
      else None
  end.
Theorem climbChk_sound Hs : forall P (e : Z) o Pt ft ot, 1 <= P ->
  climbChk P (e + c1 P) (map Z.of_nat Hs) o = Some (Pt, ft, ot) ->
  ClimbOK P e Hs /\ Pt = length Hs + P /\ ft = (clast P e Hs + c1 Pt)%Z.
Proof.
  induction Hs as [|H Hs IH]; intros P e o Pt ft ot HP HC.
  - cbn in HC. inversion HC; subst. cbn. split; [exact I|]. split; reflexivity.
  - cbn [map climbChk] in HC.
    destruct (andb (andb (Z.leb (e + c1 P) 2) (Z.even (e + c1 P))) (Z.leb 4 (Z.of_nat H))) eqn:Eb; [|discriminate].
    apply andb_prop in Eb as [Eb E4]. apply andb_prop in Eb as [E2 Ev].
    apply Z.leb_le in E2. apply Z.leb_le in E4.
    destruct (firstOK P (e + c1 P) (cand P (e + c1 P))) as [o'|] eqn:Ef; [|discriminate].
    destruct (firstOK_sound _ _ _ _ Ef) as (h & w & Hc & Ho).
    pose proof (canonC_chk P e h w (fst o') (snd o') Hc ltac:(rewrite Ho; destruct o'; reflexivity)) as HCC.
    replace (4 * (e + c1 P) + Z.of_nat H - 4)%Z with (cstep P e H + c1 (S P))%Z in HC
      by (rewrite (cstep_f P e H HP); reflexivity).
    destruct (IH (S P) (cstep P e H) o' Pt ft ot ltac:(lia) HC) as (HOK & HPt & Hft).
    pose proof (c1_ge P HP). pose proof (c1_mod4 P) as M.
    split; [|split; [cbn [length]; lia | rewrite clast_cons; exact Hft]].
    cbn [ClimbOK]. split; [lia|]. split.
    + apply Z.mod_divide in M; [|lia]. destruct M as [m Hm].
      apply Z.even_spec in Ev. destruct Ev as [k Hk]. apply Z.even_spec. exists (k - 2 * m)%Z. lia.
    + split; [exact HCC|]. split; [lia | exact HOK].
Qed.
Fixpoint hcZ (q : nat) : list Z := match q with O => [6%Z] | S q' => (2 * 4 ^ Z.of_nat (S (S q')) - 2)%Z :: hcZ q' end.
Lemma hcZ_eq q : map Z.of_nat (hc q) = hcZ q.
Proof.
  induction q as [|q IH]; [reflexivity|].
  change (hc (S q)) with (6 * Lp (S q) :: hc q). cbn [map hcZ]. rewrite IH, six_Lp. reflexivity.
Qed.
Corollary climbChk_hc q P (e : Z) o Pt ft ot : 1 <= P ->
  climbChk P (e + c1 P) (hcZ q) o = Some (Pt, ft, ot) -> andb (Z.leb ft 2) (Z.eqb (ft mod 4) 2) = true ->
  ClimbOK P e (hc q) /\ (clast P e (hc q) < 0)%Z /\ (clast P e (hc q) mod 4 = 2)%Z /\
  Pt = S q + P /\ ft = (clast P e (hc q) + c1 Pt)%Z.
Proof.
  intros HP HC Hf. rewrite <- hcZ_eq in HC.
  destruct (climbChk_sound (hc q) P e o Pt ft ot HP HC) as (HOK & HPt & Hft). rewrite hc_len in HPt.
  apply andb_prop in Hf as [Hf _]. apply Z.leb_le in Hf. pose proof (c1_ge Pt ltac:(lia)).
  split; [exact HOK|]. split; [lia|]. split; [exact (clast_mod4 q P e HP)|]. split; assumption.
Qed.
End lin3d32_climb.

Module lin3d32_dd.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d28_climb lin3d28_dd lin3d28_aend lin3d32_rho lin3d32_climb.
Definition rt_eq_dec (a b : rt) : {a = b} + {a <> b}.
Proof. decide equality. Defined.
Fixpoint decT (X : list rt) (d : nat) : option (list nat) :=
  match X with
  | [] => if Nat.eqb d 0 then Some [] else None
  | Tp :: X' => decT X' (S d)
  | T1 :: X' => match decT X' 0 with Some Ds => Some (S d :: Ds) | None => None end
  | T0 :: X' => if Nat.eqb d 0 then match decT X' 0 with Some Ds => Some (0 :: Ds) | None => None end else None
  end.
Definition psOf (a b : nat) : option ps :=
  match a, b with
  | 1, 0 => Some pA | 1, 1 => Some pB | 1, 2 => Some pBp
  | 0, 0 => Some pC | 0, 1 => Some pD | 0, 2 => Some pDp
  | _, _ => None
  end.
Fixpoint toPs (Ds : list nat) : option (list ps) :=
  match Ds with
  | [] => Some []
  | a :: b :: Ds' => match psOf a b, toPs Ds' with Some x, Some w => Some (x :: w) | _, _ => None end
  | _ => None
  end.
Definition evenW (Y : list rt) : option (list ps) :=
  match decT Y 0 with Some (2 :: Ds) => toPs (removelast Ds) | _ => None end.
Definition ddChk (Pt : nat) (f : Z) (h : nat) (w : list ps) (k : nat) : option (list ps * Z * nat) :=
  if contactChk Pt f h w then
    match ddcontact (enc (2 :: h :: dg w ++ [0])) with
    | None => None
    | Some Y =>
        match iterC k Y tE with
        | Some (Y', tE, u) =>
            match evenW Y' with
            | Some wb =>
                match rhoT wb with
                | Some (rb, _) =>
                    if list_eq_dec rt_eq_dec Y' (enc (2 :: dg wb ++ [0])) then Some (wb, rb, u) else None
                | None => None
                end
            | None => None
            end
        | _ => None
        end
    end
  else None.
Theorem ddChk_sound Pt (e : Z) h w k wb rb u : ddChk Pt (e + c1 Pt) h w k = Some (wb, rb, u) ->
  DDOK Pt e (length wb) (Z.to_nat rb) k u /\ Z.to_nat rb < Lp (length wb).
Proof.
  unfold ddChk. destruct (contactChk Pt (e + c1 Pt) h w) eqn:HC; [|discriminate].
  destruct (ddcontact (enc (2 :: h :: dg w ++ [0]))) as [Y|] eqn:HY; [|discriminate].
  destruct (iterC k Y tE) as [[[Y' T'] u']|] eqn:HI; [|discriminate].
  destruct T'; try discriminate.
  destruct (evenW Y') as [wb'|]; [|discriminate].
  destruct (rhoT wb') as [[rb' lb']|] eqn:Hr; [|discriminate].
  destruct (list_eq_dec rt_eq_dec Y' (enc (2 :: dg wb' ++ [0]))) as [EY|]; [|discriminate].
  intro E. inversion E; subst wb' rb' u'. clear E.
  destruct (rhoT_spec wb rb lb' Hr) as (Hl & Hrb & Hb).
  split; [|lia].
  intros s Hs HU HR.
  destruct (contact_is_cand Pt e h w s HC Hs HU HR) as (r & l & _ & _ & HX & _).
  exists Y. rewrite HX. split; [exact HY|]. rewrite HI, EY. unfold phiE. rewrite Hb. reflexivity.
Qed.
Definition aendChk (P : nat) (f : Z) (q k : nat) : option (list ps * Z * nat) :=
  match climbChk P f (hcZ q) (0, []) with
  | Some (Pt, ft, (h, w)) => if andb (Z.leb ft 2) (Z.eqb (ft mod 4) 2) then ddChk Pt ft h w k else None
  | None => None
  end.
Theorem aend_chk P (e : Z) q k wb rb u : 1 <= P -> aendChk P (e + c1 P) q k = Some (wb, rb, u) ->
  ClimbOK P e (hc q) /\ (clast P e (hc q) < 0)%Z /\ (clast P e (hc q) mod 4 = 2)%Z /\
  DDOK (length (hc q) + P) (clast P e (hc q)) (length wb) (Z.to_nat rb) k u /\ Z.to_nat rb < Lp (length wb).
Proof.
  intros HP. unfold aendChk.
  destruct (climbChk P (e + c1 P) (hcZ q) (0, [])) as [[[Pt ft] [h w]]|] eqn:HC; [|discriminate].
  destruct (andb (Z.leb ft 2) (Z.eqb (ft mod 4) 2)) eqn:Hf; [|discriminate].
  intro HD.
  destruct (climbChk_hc q P e (0, []) Pt ft (h, w) HP HC Hf) as (HOK & Hneg & Hm & HPt & Hft).
  rewrite Hft in HD. destruct (ddChk_sound Pt (clast P e (hc q)) h w k wb rb u HD) as [HDD Hr].
  rewrite hc_len. subst Pt. auto.
Qed.
End lin3d32_dd.

Module lin3d39_inst.
Import lin3t_round lin3b1_jump lin3d14_kappa lin3d25_comp lin3d25_window lin3d32_rho lin3d32_climb.
Local Open Scope Z_scope.
Definition c1N (P : nat) : Z := 2 * Z.of_nat P + Z.of_nat (SWN P) + 4.
Lemma c1N_eq P : (1 <= P)%nat -> c1 P = c1N P.
Proof. intro HP. rewrite c1_formula by exact HP. unfold c1N. rewrite SWN_eq. reflexivity. Qed.
Definition betaN (P : nat) : Z := c1N (S P) - 4 * c1N P + 4.
Lemma betaN_eq P : (1 <= P)%nat -> beta (FO P t1) = betaN P.
Proof. intro HP. rewrite beta_c1 by exact HP. unfold betaN. rewrite !c1N_eq by lia. reflexivity. Qed.
Definition cAN (P : nat) : Z := dN P - betaN P.
Lemma cAN_eq P : (1 <= P)%nat -> cA P = cAN P.
Proof. intro HP. unfold cA, cAN. rewrite dN_eq, betaN_eq by exact HP. reflexivity. Qed.
End lin3d39_inst.

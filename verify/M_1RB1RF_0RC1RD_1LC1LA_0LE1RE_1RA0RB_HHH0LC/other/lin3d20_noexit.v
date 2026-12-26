From L3 Require lin3d2_closure lin3d9_t1.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3c5_res lin3d14_kappa lin3d16_comp lin3d18_frame lin3d18_late lin3d18_even lin3d20_phase.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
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

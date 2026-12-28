From L3 Require Import b2_to_s3_walk e9_to_e16_pi r_to_t_count.
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3s8_absorb.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3r19_jump lin3s7_blk lin3e9_unit lin3e15_psi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Theorem wround U w T l n r : Forall (fun x => (x <= 1)%nat) U -> T = tE \/ T = t1 ->
  forall w' c e, rnd w = (w', c, e) ->
  cfgR l n (enc ((2 :: U) ++ dg w ++ [0])%nat) (tc T *> [S0]^^(if e then 4 else 0)%nat *> r) -[tm]->+
  cfgR l (3 + n) (enc (addLast c (2 :: U)%nat ++ dg w' ++ [0%nat])) (tc T *> r).
Proof.
  intros HU HT w' c e E. pose proof (bridge U w T HU HT) as HB. rewrite E in HB.
  exact (roundT_sound _ _ _ _ _ l n r HB).
Qed.
Lemma noBp_snoc X : ~ In pBp X -> ~ In pBp (X ++ [pDp]).
Proof. intros H Hi. apply in_app_or in Hi as [Hi|[Hi|[]]]; [exact (H Hi)|discriminate]. Qed.
Theorem wcontact U X l n r : Forall (fun x => (x <= 1)%nat) U -> ~ In pBp X ->
  forall w' c e, rnd (X ++ [pDp]) = (w', c, e) ->
  cfgR l n (enc ((2 :: U) ++ dg X ++ [0])%nat) (tc t1 *> [S0]^^2 *> mk6 *> [S0]^^4 *> r) -[tm]->+
  cfgR l (3 + n) (enc (addLast c (2 :: U)%nat ++ dg w' ++ [0%nat])) (tc t1 *> r).
Proof.
  intros HU HX w' c e E.
  pose proof (rndc_carry (X ++ [pDp]) (noBp_snoc X HX)) as Hc. unfold rnd in E. rewrite E in Hc.
  destruct (rndc false (X ++ [pDp])) as [[w1 c1] e1]. destruct Hc as [-> _].
  pose proof (bridge U (X ++ [pDp]) t1 HU (or_intror eq_refl)) as HB. unfold rnd in HB. rewrite E in HB.
  set (Wt := enc (U ++ dg X) ++ [T0]).
  assert (EX : enc ((2 :: U) ++ dg X ++ [0])%nat = Tp :: T1 :: Wt).
  { unfold Wt. rewrite !enc_app. cbn [enc dt repeat app]. rewrite <- !app_assoc. reflexivity. }
  assert (EY : enc ((2 :: U) ++ dg (X ++ [pDp]) ++ [0])%nat = Tp :: T1 :: Wt ++ [Tp; T1; T0]).
  { unfold Wt. rewrite dg_app. cbn [dg pdig]. rewrite !enc_app. cbn [enc dt repeat app]. rewrite <- !app_assoc.
    reflexivity. }
  change (enc (2 :: U ++ dg (X ++ [pDp]) ++ [0])%nat) with (enc ((2 :: U) ++ dg (X ++ [pDp]) ++ [0])%nat) in HB.
  rewrite EY in HB.
  assert (He0 : lin3s8_absorb.e0 Wt) by (right; exists (enc (U ++ dg X)); reflexivity).
  pose proof (lin3s8_absorb.contact_end Wt _ 4 He0 HB ltac:(lia)) as HM.
  rewrite EX. exact (mcontact_sound _ _ _ _ _ _ l n r HM).
Qed.
Lemma rndc_NF_nc u : NF u -> forall v cin v' e, rndc cin v = (v', false, e) -> rndc cin (u ++ v) = (u ++ v', false, e).
Proof.
  induction 1 as [|x u Hx Hu IH]; intros v cin v' e E; [exact E|].
  cbn [app]. destruct x; cbn in Hx; try discriminate; cbn [rndc]; rewrite (IH _ _ _ _ E); reflexivity.
Qed.
Lemma rnd_gen u y : NF u -> nfz y = true -> rnd (u ++ [y; pDp]) = (u ++ [pinc y; pB], false, true).
Proof. intros Hu Hy. unfold rnd. apply (rndc_NF_nc u Hu). destruct y; cbn in Hy; try discriminate; reflexivity. Qed.
Lemma rnd_ent1 u : NF u -> rnd (u ++ [pB; pDp; pDp]) = (u ++ [pBp; pB; pB], false, true).
Proof. intros Hu. unfold rnd. apply (rndc_NF_nc u Hu). reflexivity. Qed.
Lemma rnd_ent2 u : NF u -> rnd (u ++ [pBp; pB; pB]) = (u ++ [pC; pB; pB], false, false).
Proof. intros Hu. unfold rnd. apply (rndc_NF_nc u Hu). reflexivity. Qed.
Lemma NF_noBp u : NF u -> ~ In pBp u.
Proof. intros H Hi. unfold NF in H. rewrite Forall_forall in H. specialize (H _ Hi). discriminate. Qed.
Definition reg (hb : bool) (w : list ps) : list rt := enc ((2 :: [hdd hb]) ++ dg w ++ [0])%nat.
Lemma hdd_le hb : Forall (fun x => (x <= 1)%nat) [hdd hb].
Proof. constructor; [destruct hb; cbn; lia|constructor]. Qed.
Lemma reg_phi P hb w : okG w -> length w = P -> 1 <= idx w ->
  enc (fst (phiFN (FO P t1) (stOf P hb (idx w)))) = reg hb w /\ snd (phiFN (FO P t1) (stOf P hb (idx w))) = t1.
Proof.
  intros Hok Hl H1. destruct (okG_blk w Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  split; [|exact (proj2 (phiFN_O P _))]. rewrite (stOf_phi P hb (idx w) Hlt H1), Hb. reflexivity.
Qed.
Lemma lpow_split (a b : N) (r : side) : a <= b ->
  [S0]^^(N.to_nat b) *> r = [S0]^^(N.to_nat a) *> [S0]^^(N.to_nat (b - a)) *> r.
Proof.
  intro H. replace (N.to_nat b) with (N.to_nat a + N.to_nat (b - a))%nat by lia.
  rewrite lpow_add, Str_app_assoc. reflexivity.
Qed.
Theorem cont_gen hb u y H l n rr : NF u -> nfz y = true -> 4 <= H ->
  cfgR l n (reg hb (u ++ [y])) (tc t1 *> [S0]^^2 *> [S1]^^6 *> [S0]^^(N.to_nat H) *> rr) -[tm]->+
  cfgR l (3 + n) (reg hb (u ++ [pinc y; pB])) (tc t1 *> [S0]^^(N.to_nat (H - 4)) *> rr).
Proof.
  intros Hu Hy HH. rewrite (lpow_split 4 H) by exact HH.
  assert (Hnb : ~ In pBp (u ++ [y])).
  { apply NF_noBp. apply Forall_app. split; [exact Hu|]. constructor; [exact Hy|constructor]. }
  pose proof (wcontact [hdd hb] (u ++ [y]) l n ([S0]^^(N.to_nat (H - 4)) *> rr) (hdd_le hb) Hnb) as R.
  rewrite <- app_assoc in R. cbn [app] in R. specialize (R _ _ _ (rnd_gen u y Hu Hy)).
  exact R.
Qed.
Theorem cont_ent hb u H l n rr : NF u -> 4 <= H ->
  cfgR l n (reg hb (u ++ [pB; pDp])) (tc t1 *> [S0]^^2 *> [S1]^^6 *> [S0]^^(N.to_nat H) *> rr) -[tm]->+
  cfgR l (6 + n) (reg hb (u ++ [pC; pB; pB])) (tc t1 *> [S0]^^(N.to_nat (H - 4)) *> rr).
Proof.
  intros Hu HH. rewrite (lpow_split 4 H) by exact HH.
  assert (Hnb : ~ In pBp (u ++ [pB; pDp])).
  { intro Hi. apply in_app_or in Hi as [Hi|[Hi|[Hi|[]]]]; [exact (NF_noBp u Hu Hi)|discriminate|discriminate]. }
  pose proof (wcontact [hdd hb] (u ++ [pB; pDp]) l n ([S0]^^(N.to_nat (H - 4)) *> rr) (hdd_le hb) Hnb) as R.
  rewrite <- app_assoc in R. cbn [app] in R. specialize (R _ _ _ (rnd_ent1 u Hu)).
  eapply progress_trans; [exact R|].
  pose proof (wround [hdd hb] (u ++ [pBp; pB; pB]) t1 l (3 + n) ([S0]^^(N.to_nat (H - 4)) *> rr) (hdd_le hb)
                (or_intror eq_refl) _ _ _ (rnd_ent2 u Hu)) as R2.
  cbn [addLast] in R2. exact R2.
Qed.
Theorem wjump P hb w X D G l n rr : okG w -> okG X -> length w = P -> length X = P -> 1 <= idx w -> 1 <= idx X ->
  (Ev w - Ev X = Z.of_N D)%Z -> 1 <= D -> D <= G ->
  idx X <= idx w /\
  cfgR l n (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> rr) -[tm]->*
  cfgR l (3 * N.to_nat (idx w - idx X) + n) (reg hb X) (tc t1 *> [S0]^^(N.to_nat (G - D)) *> rr).
Proof.
  intros Hw HX Lw LX H1 H1X HE HD HG.
  set (F := FO P t1). assert (HF : famOK F) by (right; reflexivity).
  destruct (okG_blk w Hw) as (_ & Hlt & _). rewrite Lw in Hlt.
  destruct (okG_blk X HX) as (_ & HltX & _). rewrite LX in HltX.
  destruct (stOf_spec P hb (idx w) Hlt H1) as (_ & _ & _ & Hm).
  destruct (stOf_spec P hb (idx X) HltX H1X) as (_ & _ & _ & HmX).
  pose proof (stOf_psi_G P hb w Hw Lw H1) as Pw. pose proof (stOf_psi_G P hb X HX LX H1X) as PX.
  assert (Hle : idx X <= idx w).
  { destruct (N.le_gt_cases (idx X) (idx w)) as [|Hgt]; [assumption|exfalso].
    pose proof (psi_mono F (stOf P hb (idx X)) (idx X - idx w) HF HmX ltac:(unfold stOf; lia)) as Hmono.
    replace (stOf P hb (idx X) - (idx X - idx w)) with (stOf P hb (idx w)) in Hmono by (unfold stOf; lia).
    fold F in Pw, PX. lia. }
  split; [exact Hle|].
  set (k := idx w - idx X).
  assert (Esk : stOf P hb (idx w) - k = stOf P hb (idx X)) by (unfold stOf, k; lia).
  assert (Hk : k <= stOf P hb (idx w)) by (unfold stOf, k; lia).
  pose proof (used_psi F (stOf P hb (idx w)) k HF Hm Hk) as Hu. rewrite Esk in Hu. fold F in Pw, PX.
  assert (Hused : usedFN F (stOf P hb (idx w)) k = D) by lia.
  destruct (phi_jump_N F (stOf P hb (idx w)) k G l n rr HF Hm Hk ltac:(lia)) as (t & _ & Rj).
  rewrite Esk, Hused in Rj.
  destruct (reg_phi P hb w Hw Lw H1) as [E1 E2]. destruct (reg_phi P hb X HX LX H1X) as [E3 E4].
  fold F in E1, E2, E3, E4. rewrite E1, E2, E3, E4 in Rj.
  apply multistep_evstep_iff. exists t. exact Rj.
Qed.
Lemma offp_S x l : nfz x = true -> offp x (4 * l + 1) <= 4 * offp x l.
Proof. destruct x; cbn [offp nfz]; intro H; try discriminate; lia. Qed.
Lemma idx_cons x v : nfz x = true -> fex v <= valW v -> idx (x :: v) = offp x (LpN (length v)) + idx v.
Proof. intros Hx Hf. unfold idx. cbn [valW fex]. rewrite Hx. lia. Qed.
Lemma okG_fex w : okG w -> fex w <= valW w.
Proof. intro H. exact (proj1 (okG_blk w H)). Qed.
Lemma okG_ext v v' : okG v' -> length v' = S (length v) -> idx v' <= 4 * idx v + 7 -> fex v <= valW v ->
  forall u, NF u -> okG (u ++ v) ->
  okG (u ++ v') /\ idx (u ++ v') <= 4 * idx (u ++ v) + 7 /\ length (u ++ v') = S (length (u ++ v)).
Proof.
  intros Hv' Hl Hi Hf u Hu. induction Hu as [|x u Hx Hu IH]; intro Hok.
  - cbn [app]. auto.
  - cbn [app okG] in Hok. destruct Hok as [Hok Hc]. destruct (IH Hok) as (Hok' & Hi' & Hl').
    pose proof (okG_fex _ Hok) as F1. pose proof (okG_fex _ Hok') as F2.
    cbn [app]. rewrite !idx_cons by assumption. rewrite Hl', LpN_S. cbn [length].
    pose proof (offp_S x (LpN (length (u ++ v))) Hx) as Ho.
    split; [|split; [lia|lia]].
    cbn [okG]. split; [exact Hok'|].
    destruct x; cbn in Hx; try discriminate; try exact I.
    rewrite Hl', LpN_S. lia.
Qed.
Lemma okG_gen u y : NF u -> nfz y = true -> okG (u ++ [y]) ->
  okG (u ++ [pinc y; pB]) /\ length (u ++ [pinc y; pB]) = S (length (u ++ [y])).
Proof.
  intros Hu Hy Hok.
  assert (H0 : okG [pinc y; pB] /\ idx [pinc y; pB] <= 4 * idx [y] + 7 /\ fex [y] <= valW [y]).
  { destruct y; cbn in Hy; try discriminate; vm_compute; repeat split; try discriminate; exact I. }
  destruct H0 as (A & B & C).
  destruct (okG_ext [y] [pinc y; pB] A eq_refl B C u Hu Hok) as (K1 & _ & K3). split; assumption.
Qed.
Lemma okG_ent u : NF u -> okG (u ++ [pB; pDp]) ->
  okG (u ++ [pC; pB; pB]) /\ length (u ++ [pC; pB; pB]) = S (length (u ++ [pB; pDp])).
Proof.
  intros Hu Hok.
  assert (H0 : okG [pC; pB; pB] /\ idx [pC; pB; pB] <= 4 * idx [pB; pDp] + 7 /\ fex [pB; pDp] <= valW [pB; pDp]).
  { vm_compute. repeat split; try discriminate; exact I. }
  destruct H0 as (A & B & C).
  destruct (okG_ext [pB; pDp] [pC; pB; pB] A eq_refl B C u Hu Hok) as (K1 & _ & K3). split; assumption.
Qed.
Lemma Ev_gen u y : NF u -> nfz y = true -> Ev (u ++ [pinc y; pB]) = (4 * Ev (u ++ [y]) - 8)%Z.
Proof.
  intros Hu Hy. rewrite !(Ev_app u) by exact Hu.
  assert (E : Ev [pinc y; pB] = (4 * Ev [y] - 8)%Z) by (destruct y; cbn in Hy; try discriminate; reflexivity).
  rewrite E. cbn [length]. rewrite (Nat2Z.inj_succ 1), Z.pow_succ_r by lia. lia.
Qed.
Lemma Ev_ent u : NF u -> Ev (u ++ [pC; pB; pB]) = (4 * Ev (u ++ [pB; pDp]) - 8)%Z.
Proof.
  intros Hu. rewrite !(Ev_app u) by exact Hu.
  assert (E : Ev [pC; pB; pB] = (4 * Ev [pB; pDp] - 8)%Z) by reflexivity.
  rewrite E. cbn [length]. rewrite (Nat2Z.inj_succ 2), Z.pow_succ_r by lia. lia.
Qed.
Lemma cells_gen u y : nfz y = true -> cellsW (u ++ [pinc y; pB]) = cellsW (u ++ [y]) + 3.
Proof. intro Hy. rewrite !cellsW_app'. destruct y; cbn in Hy; try discriminate; cbn; lia. Qed.
Lemma cells_ent u : cellsW (u ++ [pC; pB; pB]) = cellsW (u ++ [pB; pDp]).
Proof. rewrite !cellsW_app'. reflexivity. Qed.

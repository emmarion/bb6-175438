From L3 Require lin3c9_glue lin3d23_casc lin3e1b_fastphi2 lin3s_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d31_child lin3m3_child lin3r13_psi lin3r14_win lin3s7_blk lin3s7_cells lin3r20_round lin3r20_jumpc lin3e0_fastphi lin3e15_psi lin3e16_child lin3e19_land lin3e19_head lin3e19_step lin3e19_chain lin3e19_can lin3e28_head lin3e28_crit lin3e28_can.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma psweep_01app D : forall L R, Forall (fun x => x <= 1) D ->
  lin3s_frame.psweep L (enc D ++ R) = lin3s_frame.psweep (stk D ++ L) R.
Proof.
  induction D as [|d D IH]; intros L R H; [reflexivity|].
  inversion H as [|? ? Hd HD]; subst.
  assert (ES : stk (d :: D) ++ L = stk D ++ (d + 2) :: L).
  { unfold stk. cbn [map rev]. rewrite <- app_assoc. reflexivity. }
  rewrite ES. cbn [enc]. rewrite <- app_assoc.
  destruct d as [|[|d]]; [| |lia]; cbn [dt repeat app lin3s_frame.psweep Nat.add]; apply IH; exact HD.
Qed.
Lemma psweepF v : NF v ->
  lin3s_frame.psweep [3] (enc (dg (v ++ [pA; pDp]) ++ [0%nat])) = Some (2 :: 2 :: 3 :: 3 :: 3 :: stk (dg v) ++ [3]).
Proof.
  intro Hn. rewrite dg_app. cbn [dg pdig app]. rewrite <- app_assoc. cbn [app].
  rewrite enc_app, (psweep_01app _ _ _ (dg_le1 v Hn)). reflexivity.
Qed.
Lemma resume2F v : lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE 2) 2 ++ 3 :: 3 :: 3 :: stk (dg v) ++ [3]) [Tp] =
  enc (2 :: dg v ++ [1; 1; 1; 1; 1; 0]%nat).
Proof.
  cbn [keyE lin3c9_glue.c7toks app].
  assert (ES : 2 :: 3 :: 3 :: 3 :: 3 :: 3 :: stk (dg v) ++ [3] = stk (1 :: dg v ++ [1; 1; 1; 1; 1; 0]%nat)).
  { unfold stk. cbn [map rev]. rewrite !map_app, !rev_app_distr. cbn [map rev app Nat.add]. reflexivity. }
  rewrite ES.
  pose proof (walk_stk (1 :: dg v ++ [1; 1; 1; 1; 1; 0]%nat) [Tp] ltac:(discriminate) eq_refl) as W.
  rewrite (walk_wfold _ _ _ W). cbn [inc_head tl0]. rewrite app_nil_r. reflexivity.
Qed.
Lemma dg_rpu v : forall b, NF v -> b <= 1 -> b :: dg v = dg (rpu b v) ++ [lastb b v].
Proof.
  induction v as [|y v IH]; intros b Hn Hb; [reflexivity|].
  inversion Hn as [|? ? Hy Hv]; subst.
  cbn [rpu dg lastb]. rewrite (pdig_mk b (phi_ y) Hb (phi_le1 y)), (pdig_hl' y Hy).
  cbn [app]. rewrite (IH (plo y) Hv (plo_le1 y Hy)). reflexivity.
Qed.
Lemma lastb_snoc v y : forall b, lastb b (v ++ [y]) = plo y.
Proof. induction v as [|z v IH]; intro b; [reflexivity|]. cbn [app lastb]. apply IH. Qed.
Definition Rof (x : ps) (v' : list ps) : list ps := rpu (plo x) (v' ++ [pB; pB]) ++ [pB].
Lemma head2F x v' : NF (x :: v') ->
  enc (2 :: dg (x :: v') ++ [1; 1; 1; 1; 1; 0]%nat) = enc ((2 :: [phi_ x]) ++ dg (Rof x v') ++ [0%nat]).
Proof.
  intro Hn. inversion Hn as [|? ? Hx Hv]; subst. f_equal. unfold Rof.
  assert (HV : NF (v' ++ [pB; pB])) by (apply NF_app; split; [exact Hv | repeat constructor]).
  pose proof (dg_rpu (v' ++ [pB; pB]) (plo x) HV (plo_le1 x Hx)) as E.
  replace (v' ++ [pB; pB]) with ((v' ++ [pB]) ++ [pB]) in E at 3 by (rewrite <- app_assoc; reflexivity).
  rewrite lastb_snoc in E. cbn [plo] in E.
  cbn [dg app]. rewrite (pdig_hl' x Hx). cbn [app]. do 2 f_equal.
  rewrite (dg_app (rpu _ _) [pB]). cbn [dg pdig app]. rewrite <- app_assoc. cbn [app].
  assert (E2 : dg v' ++ [1; 1; 1; 1; 1; 0]%nat = dg (v' ++ [pB; pB]) ++ [1; 0]%nat).
  { rewrite dg_app. cbn [dg pdig app]. rewrite <- app_assoc. reflexivity. }
  rewrite E2.
  change (plo x :: dg (v' ++ [pB; pB]) ++ [1; 0]%nat) with ((plo x :: dg (v' ++ [pB; pB])) ++ [1; 0]%nat).
  rewrite E, <- app_assoc. reflexivity.
Qed.
Local Open Scope N_scope.
Definition GSt (P : nat) (h : N) (w : list ps) (s : N) : Prop :=
  (h = 0 \/ h = 1) /\ okG w /\ length w = P /\ 1 <= idx w /\ s = idx w + offO P h.
Lemma GSt_facts P h w s : GSt P h w s ->
  s <= 2 * LpN P /\ phiON P s = (2 :: N.to_nat h :: dg w ++ [0])%nat /\
  (psi (FO P tE) s = Ev w + Z.of_N (hvO P h) - (4 * Z.of_nat P + 9))%Z.
Proof.
  intros (Hh & Hok & Hl & H1 & ->).
  destruct (okG_blk w Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  assert (HF : famOK (FO P tE)) by (left; reflexivity).
  destruct (region_ok (FO P tE) h (idx w) HF Hlt H1 ltac:(discriminate) ltac:(intros _; exact Hh))
    as (R1 & R2 & R3 & R4).
  fold (offO P h) in R1, R2, R3, R4. cbn [maxSN] in R4.
  split; [exact R4|]. split.
  - unfold phiON, offO, offR. cbn [isOdd levF]. rewrite !blkFast_eq.
    destruct Hh as [-> | ->]; cbn [N.eqb Pos.eqb].
    + destruct (N.eqb_spec (idx w + (LpN P + 1)) 0); [lia|].
      destruct (N.leb_spec (idx w + (LpN P + 1)) (LpN P)); [lia|].
      replace (idx w + (LpN P + 1) - LpN P - 1) with (idx w) by lia. rewrite Hb. reflexivity.
    + destruct (N.eqb_spec (idx w + 1) 0); [lia|]. destruct (N.leb_spec (idx w + 1) (LpN P)); [|lia].
      replace (idx w + 1 - 1) with (idx w) by lia. rewrite Hb. reflexivity.
  - rewrite (psi_fam_G (FO P tE) _ HF R4) by (rewrite R2; cbn [levF]; exact Hlt).
    rewrite R1, R2, R3. cbn [levF baseF tlen tc length]. rewrite Hb.
    pose proof (LpN_q P) as HL. unfold hvO, offO, offR. cbn [isOdd levF].
    destruct Hh as [-> | ->]; cbn [N.eqb Pos.eqb]; lia.
Qed.
Lemma GSt_blk P h r : (h = 0 \/ h = 1) -> 1 <= r -> r < LpN P -> GSt P h (blkN P r) (r + offO P h).
Proof.
  intros Hh H1 Hr. unfold GSt. rewrite (idx_blkN P r Hr).
  split; [exact Hh|]. split; [apply blk_okG; exact Hr|]. split; [apply blkN_length|]. split; [exact H1 | reflexivity].
Qed.
Theorem stepb_exK P s h wb G H h' X s' k2 W1 u s2 : OSt P h wb s -> GSt P h' X s' -> 3 <= G ->
  (Ev X + Z.of_N (hvO P h') + Z.of_N G = Z.of_N (Tv wb) - 4 * Z.of_N (nfrz wb) + Z.of_N (hvO P h) + 2)%Z ->
  rndK k2 (X ++ [pDp]) = Some (W1, u) -> OSt (S P) h' W1 s2 -> N.of_nat u <= H ->
  stepb P s G H (s - s', 2%nat, k2, S P, s2) = Some (H - N.of_nat u).
Proof.
  intros HS HG HG3 E HR HS2 Hu.
  destruct (OSt_facts _ _ _ _ HS) as (Hs & Hs1 & _ & _ & _ & _ & Hpsi).
  destruct (GSt_facts _ _ _ _ HG) as (Hs' & Hphi' & Hpsi').
  destruct (OSt_facts _ _ _ _ HS2) as (Hs2 & _ & _ & _ & _ & Hphi2 & _).
  assert (Hh' : h' = 0 \/ h' = 1) by (destruct HG as (Hh & _); exact Hh).
  assert (Epsi : (psi (FO P tE) s' = psi (FO P tE) s - Z.of_N (G - 2))%Z) by lia.
  assert (HG2 : 1 <= G - 2) by lia.
  destruct (land (FO P tE) s s' (G - 2) (or_introl eq_refl) Hs Hs' HG2 Epsi) as [Hle Hus].
  unfold stepb.
  assert (B1 : ((s - s' <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s (s - s') + N.of_nat 2 =? G))%bool = true).
  { rewrite Hus. apply andb_true_intro; split; [apply andb_true_intro; split|]; [apply N.leb_le | apply N.leb_le | apply N.eqb_eq]; lia. }
  rewrite B1. replace (s - (s - s')) with s' by lia.
  rewrite Hphi', snoc_word.
  assert (HH : Forall (fun x => (x <= 1)%nat) [N.to_nat h']).
  { constructor; [destruct Hh' as [-> | ->]; cbn; lia | constructor]. }
  pose proof (rndK_iterC [N.to_nat h'] HH k2 _ _ _ HR) as HI.
  change (2 :: [N.to_nat h'] ++ dg (X ++ [pDp]) ++ [0])%nat with (2 :: N.to_nat h' :: dg (X ++ [pDp]) ++ [0])%nat in HI.
  rewrite HI.
  change (2 :: [N.to_nat h'] ++ dg W1 ++ [0])%nat with (2 :: N.to_nat h' :: dg W1 ++ [0])%nat.
  rewrite <- Hphi2, rts_eqb_refl.
  assert (B2 : (N.of_nat u <=? H) = true) by (apply N.leb_le; exact Hu).
  assert (B3 : (s2 <=? 2 * LpN (S P)) = true) by (apply N.leb_le; exact Hs2).
  rewrite B2, B3. reflexivity.
Qed.
Definition VZ (P : nat) (h : N) (w : list ps) : Z := (Z.of_N (Tv w) + Z.of_N (hvO P h) - 4 * Z.of_N (nfrz w))%Z.
Fixpoint VfinZ (G : N) (Hs : list N) (V : Z) : Z :=
  match Hs with H :: Hs' => VfinZ H Hs' (4 * (V + 2 - Z.of_N G) - 4)%Z | [] => (16 * V - 84)%Z end.
Lemma nfrz_snoc u v : NF u -> nfrz (u ++ v) = nfrz v.
Proof. induction 1 as [|x w Hx _ IH]; [reflexivity|]. cbn [app nfrz]. rewrite Hx, IH. reflexivity. Qed.
Theorem chain_exV Hs : forall P h wb s G, OSt P h wb s -> ChOK P h wb G Hs ->
  exists cs fin sf hf wf, chainb P s G Hs cs fin = Some ((P + length Hs + 2)%nat, sf, 4%nat) /\
    OSt (P + length Hs + 2) hf wf sf /\ VZ (P + length Hs + 2) hf wf = VfinZ G Hs (VZ P h wb).
Proof.
  induction Hs as [|H Hs IH]; intros P h wb s G HS HC.
  - destruct HC as (-> & u & Hu & ->).
    destruct (finalb_ex P s h u HS Hu) as [F HSf].
    exists (@nil step), (1, 2%nat, 3%nat, S (S P), valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h),
      (valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h), h, (u ++ [pC; pA; pC; pA; pDp]).
    cbn [length chainb VfinZ]. replace (P + 0 + 2)%nat with (S (S P)) by lia. split; [exact F|]. split; [exact HSf|].
    unfold VZ. rewrite !Tv_app, !(nfrz_snoc u _ Hu), !hvO_S. cbn [length Tv tdg nfrz nfz].
    change (4 ^ N.of_nat 5) with 1024. change (4 ^ N.of_nat 4) with 256. change (4 ^ N.of_nat 3) with 64.
    change (4 ^ N.of_nat 2) with 16. change (4 ^ N.of_nat 1) with 4. lia.
  - destruct HC as (h' & w' & Hn & Hok & Hl & Hh & HG & E & HC').
    destruct (stepb_ex P s h wb G H h' w' HS Hn Hok Hl Hh HG E) as [St HS2].
    destruct (IH _ _ _ _ _ HS2 HC') as (cs & fin & sf & hf & wf & Ec & HSf & EV).
    exists ((s - (valW w' + offO P h'), 2%nat, 0%nat, S P, valW (w' ++ [pDp]) + offO (S P) h') :: cs), fin, sf, hf, wf.
    cbn [length chainb VfinZ]. rewrite St.
    replace (P + S (length Hs) + 2)%nat with (S P + length Hs + 2)%nat by lia. split; [exact Ec|]. split; [exact HSf|].
    rewrite EV. f_equal. unfold VZ. rewrite Tv_app, (nfrz_Dp w' Hn), hvO_S. cbn [length Tv tdg].
    change (4 ^ N.of_nat 1) with 4. lia.
Qed.
Theorem chainK_ex P s h wb G H Hs h' X s' k2 W1 u s2 : OSt P h wb s -> GSt P h' X s' -> 3 <= G ->
  (Ev X + Z.of_N (hvO P h') + Z.of_N G = Z.of_N (Tv wb) - 4 * Z.of_N (nfrz wb) + Z.of_N (hvO P h) + 2)%Z ->
  rndK k2 (X ++ [pDp]) = Some (W1, u) -> OSt (S P) h' W1 s2 -> N.of_nat u <= H ->
  ChOK (S P) h' W1 (H - N.of_nat u) Hs ->
  exists cs fin sf hf wf, chainb P s G (H :: Hs) cs fin = Some ((P + length Hs + 3)%nat, sf, 4%nat) /\
    OSt (P + length Hs + 3) hf wf sf /\ VZ (P + length Hs + 3) hf wf = VfinZ (H - N.of_nat u) Hs (VZ (S P) h' W1).
Proof.
  intros HS HG HG3 E HR HS2 Hu HC.
  pose proof (stepb_exK P s h wb G H h' X s' k2 W1 u s2 HS HG HG3 E HR HS2 Hu) as E1.
  destruct (chain_exV Hs (S P) h' W1 s2 (H - N.of_nat u) HS2 HC) as (cs & fin & sf & hf & wf & Ec & HSf & EV).
  replace (S P + length Hs + 2)%nat with (P + length Hs + 3)%nat in Ec, HSf, EV by lia.
  exists ((s - s', 2%nat, k2, S P, s2) :: cs), fin, sf, hf, wf. split; [|split; [exact HSf | exact EV]].
  cbn [chainb]. rewrite E1. exact Ec.
Qed.
Section Climb3.
Variables (n k0 j : nat) (e1 : N).
Hypothesis Hk0 : (1 <= k0)%nat.
Hypothesis Hkj : (k0 <= j)%nat.
Hypothesis Hn : (2 * k0 + j + 2 <= n)%nat.
Hypothesis Hsz : 8 * N.of_nat n + 7 <= p4 k0.
Hypothesis He4 : e1 mod 4 = 0.
Hypothesis Hwj : okW (lowW e1 j).
Hypothesis Hcr : Tv (lowW e1 j) + 4 * N.of_nat n + 15 <= p4 (S j).
Let phD := phaseD n k0 j 0 Hk0 Hkj Hn Hsz eq_refl (dummy0 j).
Let a4' := a4 j e1 He4.
Lemma okWW3 t M e : InvW j e1 t e -> (j + t <= M)%nat -> (M <= S n + t)%nat -> okW (lowW e M).
Proof.
  intros HI HM HMn. unfold InvW in HI.
  destruct (lowW_hi (M - (j + t)) (j + t) e) as [u Eu]. replace (M - (j + t) + (j + t))%nat with M in Eu by (clear - HM; lia).
  assert (Ev : lowW e (j + t) = lowW e1 j ++ repeat pD t).
  { rewrite lin3r20_jumpc.lowW_mod, HI, (lowW_shift _ j t a4'), <- lin3r20_jumpc.lowW_mod. reflexivity. }
  pose proof (NF_lowW e M) as HN. pose proof (sD_NF_bnd _ HN) as B. rewrite lowW_length in B.
  rewrite Eu, Ev in HN, B |- *. apply okW_crit2; [exact (proj1 (proj1 (NF_app _ _) HN)) | apply okW_snocD; [apply NF_lowW | exact Hwj] |].
  rewrite Tv_app, Tv_repD, repeat_length, length_app, lowW_length, repeat_length.
  replace (N.of_nat (S (j + t))) with (N.of_nat t + N.of_nat (S j)) by (clear; lia). rewrite N.pow_add_r.
  assert (Hpt : N.of_nat t + 1 <= 4 ^ N.of_nat t).
  { pose proof (N.pow_gt_lin_r 4 (N.of_nat t) ltac:(lia)). lia. }
  pose proof Hcr as Hcr'. revert Hcr' B Hpt.
  generalize (Tv (lowW e1 j)), (4 ^ N.of_nat (S j)), (4 ^ N.of_nat t), (sD (u ++ lowW e1 j ++ repeat pD t)).
  clear - HMn. intros T Q X D Hcr B Hp.
  assert (H1 : (T + 4 * N.of_nat n + 15) * X <= Q * X) by (apply N.mul_le_mono_r; exact Hcr).
  assert (H2 : (4 * N.of_nat n + 15) * (N.of_nat t + 1) <= (4 * N.of_nat n + 15) * X) by (apply N.mul_le_mono_l; exact Hp).
  assert (H3 : D <= 4 * N.of_nat (S n + t)) by lia.
  nia.
Qed.
Lemma phaseW3 d : forall t q M e, (t + d = k0)%nat -> (j + 2 * k0 <= q + t + 1)%nat -> (j + t <= M)%nat ->
  (M <= S n + t)%nat -> (M + q + 2 <= 2 * n)%nat ->
  e mod 4 = 0 -> p4 (q + 2) <= e -> e < 2 * p4 (S M) -> InvW j e1 t e ->
  ChOK (S M) (hOf M e) (lowW e M ++ [pDp]) (Gq q) (Hq q).
Proof.
  induction d as [|d IH]; intros t q M e Et Eq EM EMt EMq H4 Hlo Hhi HI.
  - assert (Etk : t = k0) by (clear - Et; lia). subst t.
    assert (A1 : q = (k0 - 1 + (q - (k0 - 1)))%nat) by (clear - Eq Hkj Hk0; lia).
    assert (A2 : (S k0 <= M)%nat) by (clear - EM Hkj Hk0; lia).
    assert (A3 : 4 * N.of_nat (M + (q - (k0 - 1))) + 7 <= p4 k0) by (clear - EMq Eq Hsz Hk0; lia).
    assert (A4 : (q - (k0 - 1))%nat = O -> (e / p4 (S k0)) mod 4 = 2) by (intro Z0; exfalso; clear - Z0 Eq Hkj Hk0; lia).
    apply (phD (q - (k0 - 1)) q M e A1 H4 Hlo Hhi); [| exact A4 | exact A2 | exact A3].
    unfold InvW in HI. pose proof (N.div_mod e (p4 (S (j + k0))) ltac:(pose proof (p4_pos (S (j + k0))); lia)) as ED.
    rewrite HI in ED. rewrite ED.
    apply N.divide_add_r; [apply N.divide_mul_l, p4_div; clear; lia|].
    pose proof (N.div_mod (e1 mod p4 (S j)) 4 ltac:(lia)) as E4. rewrite a4', N.add_0_r in E4. rewrite E4.
    exists (e1 mod p4 (S j) / 4). rewrite (pow4_S k0). ring.
  - destruct q as [|q']; [clear - Eq Et Hkj Hk0; lia|].
    replace (S q' + 2)%nat with (S (S (S q'))) in Hlo by (clear; lia). rewrite (pow4_S (S (S q'))) in Hlo.
    assert (H4' : (4 * e - 2 * p4 (S (S q'))) mod 4 = 0).
    { rewrite (pow4_S (S q')) in Hlo |- *. replace (2 * (4 * p4 (S q'))) with (4 * (2 * p4 (S q'))) by (clear; lia). apply sub_mod4. clear - Hlo. lia. }
    assert (Hge : 2 * p4 (S (S q')) <= 4 * e) by (clear - Hlo; lia).
    assert (Hjq : (S (j + S t) <= S (S q'))%nat) by (clear - Eq Et Hkj Hk0; lia).
    assert (HI' : InvW j e1 (S t) (4 * e - 2 * p4 (S (S q')))).
    { unfold InvW in *.
      destruct (p4_div (S (j + S t)) (S (S q')) Hjq) as [cc Ec]. rewrite Ec in Hge |- *.
      set (Mo := p4 (S (j + S t))) in *.
      assert (Hle : 2 * cc * Mo <= 4 * e) by (clear - Hge; lia).
      replace (4 * e - 2 * (cc * Mo)) with (4 * e - 2 * cc * Mo) by (clear; lia).
      rewrite <- (N.Div0.mod_add (4 * e - 2 * cc * Mo) (2 * cc) Mo).
      replace (4 * e - 2 * cc * Mo + 2 * cc * Mo) with (4 * e) by (clear - Hle; lia).
      unfold Mo. replace (S (j + S t)) with (S (S (j + t))) by (clear; lia). rewrite (pow4_S (S (j + t))).
      rewrite N.Div0.mul_mod_distr_l, HI, (pow4_S t). ring. }
    assert (B1 : (j + S t <= S M)%nat) by (clear - EM; lia).
    assert (B2 : (S M <= S n + S t)%nat) by (clear - EMt; lia).
    apply num_step; [exact H4 | exact Hhi | exact Hge | exact (okWW3 (S t) (S M) _ HI' B1 B2) |].
    assert (C1 : (S t + d = k0)%nat) by (clear - Et; lia).
    assert (C2 : (j + 2 * k0 <= q' + S t + 1)%nat) by (clear - Eq; lia).
    assert (C3 : (S M + q' + 2 <= 2 * n)%nat) by (clear - EMq; lia).
    apply (IH (S t) q' (S M) _ C1 C2 B1 B2 C3 H4'); [| |exact HI'].
    + replace (q' + 2)%nat with (S (S q')) by (clear; lia). clear - Hlo. lia.
    + rewrite (pow4_S (S M)). clear - Hhi. lia.
Qed.
Theorem climb3 : p4 (n - 1) <= e1 -> e1 < 2 * p4 (S (S n)) ->
  okW (lowW e1 (S n)) /\ ChOK (S (S n)) (hOf (S n) e1) (lowW e1 (S n) ++ [pDp]) (Gq (n - 3)) (Hq (n - 3)).
Proof.
  intros Hlo Hhi.
  assert (I0 : InvW j e1 0 e1) by (unfold InvW; rewrite Nat.add_0_r, N.mul_1_l; reflexivity).
  assert (D1 : (j + 0 <= S n)%nat) by (clear - Hn; lia). assert (D2 : (S n <= S n + 0)%nat) by (clear; lia).
  split; [exact (okWW3 0 (S n) e1 I0 D1 D2)|].
  assert (D3 : (0 + k0 = k0)%nat) by reflexivity.
  assert (D4 : (j + 2 * k0 <= n - 3 + 0 + 1)%nat) by (clear - Hn Hk0; lia).
  assert (D5 : (S n + (n - 3) + 2 <= 2 * n)%nat) by (clear - Hn Hk0; lia).
  apply (phaseW3 k0 0 (n - 3) (S n) e1 D3 D4 D1 D2 D5 He4); [|exact Hhi|exact I0].
  replace (n - 3 + 2)%nat with (n - 1)%nat by (clear - Hn Hk0; lia). exact Hlo.
Qed.
End Climb3.
Definition VoutZ (P : nat) (eb : N) : Z := VfinZ (Gq (S P - 3)) (Hq (S P - 3)) (4 * Z.of_N eb - 4)%Z.
Theorem tailK_ex P k0 j h0 W0 s0 G0 h1 r1 k2 W1 u eb : let n := S P in
  (2 <= P)%nat -> (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= n)%nat -> 8 * N.of_nat n + 7 <= p4 k0 ->
  OSt n h0 W0 s0 -> 3 <= G0 ->
  (h1 = 0 \/ h1 = 1) -> 1 <= r1 -> r1 < LpN n ->
  (Ev (blkN n r1) + Z.of_N (hvO n h1) + Z.of_N G0 = Z.of_N (Tv W0) - 4 * Z.of_N (nfrz W0) + Z.of_N (hvO n h0) + 2)%Z ->
  rndK k2 (blkN n r1 ++ [pDp]) = Some (W1, u) ->
  NF W1 -> okW W1 -> length W1 = S n ->
  N.of_nat u + 3 <= 6 * LpN (n - 2) ->
  eb + (6 * LpN (n - 2) - N.of_nat u) = Tv W1 + hvO (S n) h1 + 2 ->
  eb mod 4 = 0 -> p4 (n - 1) <= eb -> eb < 2 * p4 (S (S n)) ->
  okW (lowW eb j) -> Tv (lowW eb j) + 4 * N.of_nat n + 15 <= p4 (S j) ->
  exists cs fin sf hf wf, chainb n s0 G0 (gapsN (P - 1) ++ [6]) cs fin = Some ((2 * P + 3)%nat, sf, 4%nat) /\
    OSt (2 * P + 3) hf wf sf /\ VZ (2 * P + 3) hf wf = VoutZ P eb.
Proof.
  intros n HP Hk0 Hkj Hn Hsz HS HG3 Hh1 Hr1 Hr1L EX HR HN1 Hok1 Hl1 Hu Eeb Hb4 Hblo Hbhi Hwb Hcb.
  assert (Hn3 : (3 <= n)%nat) by (unfold n; clear - HP; lia).
  destruct (climb3 n k0 j eb Hk0 Hkj Hn Hsz Hb4 Hwb Hcb Hblo Hbhi) as [Hok2 HC2].
  destruct (dec_val (S n) eb Hb4 Hbhi) as [Hh2 Ev2].
  assert (EG : gapsN (P - 1) ++ [6] = Gq (n - 2) :: Hq (n - 2)).
  { rewrite <- Hq_S. unfold n. clear - HP. destruct P as [|P']; [lia|].
    replace (S (S P') - 2)%nat with P' by lia. replace (S P' - 1)%nat with P' by lia. reflexivity. }
  assert (EH : Hq (n - 2) = Gq (n - 3) :: Hq (n - 3)).
  { replace (n - 2)%nat with (S (n - 3)) by (clear - Hn3; lia). apply Hq_S. }
  assert (EGq : Gq (n - 2) = 6 * LpN (n - 2)).
  { replace (n - 2)%nat with (S (n - 3)) by (clear - Hn3; lia). reflexivity. }
  rewrite EG.
  pose proof (GSt_blk n h1 r1 Hh1 Hr1 Hr1L) as HG.
  pose proof (OSt_NF (S n) h1 W1 HN1 Hok1 Hl1 ltac:(lia) Hh1) as HS1.
  assert (HC : ChOK (S n) h1 W1 (Gq (n - 2) - N.of_nat u) (Hq (n - 2))).
  { rewrite EH, EGq. cbn [ChOK]. exists (hOf (S n) eb), (lowW eb (S n)).
    split; [apply NF_lowW|]. split; [exact Hok2|]. split; [apply lowW_length|]. split; [exact Hh2|].
    split; [clear - Hu; lia|]. split; [|exact HC2].
    rewrite (nfrz_NF W1 HN1). clear - Ev2 Eeb Hu. lia. }
  assert (Hu' : N.of_nat u <= Gq (n - 2)) by (rewrite EGq; clear - Hu; lia).
  destruct (chainK_ex n s0 h0 W0 G0 (Gq (n - 2)) (Hq (n - 2)) h1 (blkN n r1) (r1 + offO n h1) k2 W1 u
              (valW W1 + offO (S n) h1) HS HG HG3 EX HR HS1 Hu' HC) as (cs & fin & sf & hf & wf & Ec & HSf & EV).
  assert (EL : (n + length (Hq (n - 2)) + 3 = 2 * P + 3)%nat).
  { assert (LH : forall q, length (Hq q) = q).
    { intro q. destruct q as [|q']; [reflexivity|]. cbn [Hq]. rewrite length_app, gapsN_len. cbn. lia. }
    rewrite LH. unfold n. clear - HP. lia. }
  rewrite EL in Ec, HSf, EV. exists cs, fin, sf, hf, wf. split; [exact Ec|]. split; [exact HSf|].
  rewrite EV. unfold VoutZ. fold n. rewrite EH. cbn [VfinZ]. f_equal.
  unfold VZ. rewrite (nfrz_NF W1 HN1). rewrite EGq. clear - Eeb Hu. lia.
Qed.
Theorem cert_F2 P rho gbc c Yd x v' kr ur W0 k0 j h1 r1 k2 W1 u eb : let n := S P in
  let wJ := (x :: v') ++ [pA; pDp] in let h0 := N.of_nat (phi_ x) in
  (2 <= P)%nat -> rho <= LpN n - 1 -> 3 <= gbc ->
  dsweep (VplN n) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  NF (x :: v') -> okW wJ -> length wJ = n ->
  (psi (FE n tE) (valW wJ) = psi (FE n tE) rho - Z.of_N (gbc - 2))%Z ->
  rndK kr (Rof x v') = Some (W0, ur) ->
  NF W0 -> okW W0 -> length W0 = n -> N.of_nat ur + 3 <= 6 * LpN P ->
  (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= n)%nat -> 8 * N.of_nat n + 7 <= p4 k0 ->
  (h1 = 0 \/ h1 = 1) -> 1 <= r1 -> r1 < LpN n ->
  (Ev (blkN n r1) + Z.of_N (hvO n h1) + Z.of_N (6 * LpN P - N.of_nat ur) =
   Z.of_N (Tv W0) + Z.of_N (hvO n h0) + 2)%Z ->
  rndK k2 (blkN n r1 ++ [pDp]) = Some (W1, u) ->
  NF W1 -> okW W1 -> length W1 = S n ->
  N.of_nat u + 3 <= 6 * LpN (n - 2) ->
  eb + (6 * LpN (n - 2) - N.of_nat u) = Tv W1 + hvO (S n) h1 + 2 ->
  eb mod 4 = 0 -> p4 (n - 1) <= eb -> eb < 2 * p4 (S (S n)) ->
  okW (lowW eb j) -> Tv (lowW eb j) + 4 * N.of_nat n + 15 <= p4 (S j) ->
  exists ct sf inc hf wf, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\
    OSt (2 * P + 3) hf wf sf /\ VZ (2 * P + 3) hf wf = VoutZ P eb.
Proof.
  intros n wJ h0 HP Hr Hg Ed EY Hn Hok Hl Epsi HR0 HN0 Hok0 Hl0 Hur Hk0 Hkj Hnn Hsz Hh1 Hr1 Hr1L EX HR1 HN1 Hok1 Hl1 Hu
         Eeb Hb4 Hblo Hbhi Hwb Hcb.
  assert (Hh0 : h0 = 0 \/ h0 = 1) by (unfold h0; destruct x; cbn; auto).
  assert (HS0 : OSt n h0 W0 (valW W0 + offO n h0)) by (apply OSt_NF; [exact HN0 | exact Hok0 | exact Hl0 | unfold n; lia | exact Hh0]).
  assert (EX' : (Ev (blkN n r1) + Z.of_N (hvO n h1) + Z.of_N (6 * LpN P - N.of_nat ur) =
                 Z.of_N (Tv W0) - 4 * Z.of_N (nfrz W0) + Z.of_N (hvO n h0) + 2)%Z)
    by (rewrite (nfrz_NF W0 HN0); lia).
  destruct (tailK_ex P k0 j h0 W0 _ (6 * LpN P - N.of_nat ur) h1 r1 k2 W1 u eb HP Hk0 Hkj Hnn Hsz HS0 ltac:(lia)
              Hh1 Hr1 Hr1L EX' HR1 HN1 Hok1 Hl1 Hu Eeb Hb4 Hblo Hbhi Hwb Hcb) as (cs & fin & sf & hf & wf & Ec & HSf & EV).
  fold n in Ec.
  assert (HE : ESt n wJ (valW wJ)).
  { unfold ESt. split; [exact Hok|]. split.
    - unfold wJ. replace ((x :: v') ++ [pA; pDp]) with (((x :: v') ++ [pA]) ++ [pDp]) by (rewrite <- app_assoc; reflexivity).
      apply fzl_Dp. apply NF_app. split; [exact Hn | repeat constructor].
    - split; [exact Hl|]. split; [unfold n; lia | reflexivity]. }
  destruct (ESt_facts _ _ _ HE) as (Hr' & Hphi & _).
  assert (HU : 1 <= gbc - 2) by lia.
  destruct (land (FE n tE) rho (valW wJ) (gbc - 2) (or_introl eq_refl) Hr Hr' HU Epsi) as [Hle Hus].
  destruct (OSt_facts _ _ _ _ HS0) as (_ & _ & _ & _ & _ & Hphi0 & _).
  exists (rho - valW wJ, 2%nat, kr, n, valW W0 + offO n h0, cs, fin), sf, (incOf cs fin kr (rho - valW wJ)), hf, wf.
  split; [|split; [exact HSf | exact EV]].
  unfold childChk. fold n.
  assert (B1 : (Nat.leb 2 P && (rho - valW wJ <=? rho) && (rho <=? LpN n - 1) && Nat.leb 2 3 &&
                (usedFN (FE n tE) rho (rho - valW wJ) + N.of_nat 2 =? gbc))%bool = true).
  { rewrite Hus. repeat (apply andb_true_intro; split);
      [apply Nat.leb_le; lia | apply N.leb_le; lia | apply N.leb_le; lia | reflexivity | apply N.eqb_eq; lia]. }
  rewrite B1, Ed, EY. replace (rho - (rho - valW wJ)) with (valW wJ) by lia.
  rewrite Hphi. change (enc (2 :: dg wJ ++ [0])%nat) with (Tp :: T1 :: enc (dg wJ ++ [0])%nat).
  unfold wJ at 1. rewrite (psweepF (x :: v') Hn).
  assert (HF : Forall (le 2) (2 :: 3 :: 3 :: 3 :: stk (dg (x :: v')) ++ [3])%nat).
  { repeat (constructor; [lia|]). apply Forall_app. split; [apply stk_ge2 | repeat constructor]. }
  rewrite (forallb_le2 _ HF), resume2F, (head2F x v' Hn).
  assert (HH : Forall (fun y => (y <= 1)%nat) [phi_ x]) by (constructor; [apply phi_le1 | constructor]).
  pose proof (rndK_iterC [phi_ x] HH kr _ _ _ HR0) as HI.
  change (2 :: [phi_ x] ++ dg (Rof x v') ++ [0])%nat with ((2 :: [phi_ x]) ++ dg (Rof x v') ++ [0])%nat in HI.
  rewrite HI, Hphi0.
  assert (Eh : N.to_nat h0 = phi_ x) by (unfold h0; apply Nat2N.id).
  rewrite Eh. change (2 :: [phi_ x] ++ dg W0 ++ [0])%nat with (2 :: phi_ x :: dg W0 ++ [0])%nat.
  rewrite rts_eqb_refl.
  assert (B2 : (N.of_nat ur <=? 6 * LpN P) = true) by (apply N.leb_le; lia).
  rewrite B2. cbn [andb]. rewrite Ec. reflexivity.
Qed.

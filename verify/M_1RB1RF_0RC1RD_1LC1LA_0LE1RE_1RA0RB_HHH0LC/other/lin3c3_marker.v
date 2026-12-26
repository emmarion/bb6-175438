From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3r_count lin3t_round lin3t_count lin3g_lang2 lin3c3_cells.
From Coq Require Import List Arith Lia ZArith Bool.
Import ListNotations.
Definition mk6 : list Sym := [1;1;1;1;1;1].
Definition dgt (d : nat) : list rt := match d with O => [T0] | S k => repeat Tp k ++ [T1] end.
Lemma rs_dgt d r : rs (dgt d) r = [0]^^d *> [1;1;1] *> r.
Proof.
  destruct d as [|k]; [reflexivity|]. cbn [dgt]. rewrite rs_repP. cbn [rs rc].
  change ([0;1;1;1] *> r) with (0 >> [1;1;1] *> r). rewrite zeros_snoc. reflexivity.
Qed.
Definition idw (T : tailT) (g : nat) : option (list rt * tailT) :=
  match T, g with
  | tE, _ => Some (dgt g ++ [T0], tE)
  | t1, O => Some ([T0; T0], t1)
  | t11, O => Some ([T0; T0], t11)
  | t011, O => Some ([T1; T0], t11)
  | t0011, O => Some ([Tp; T1; T0], t11)
  | _, _ => None
  end.
Theorem mark_ident X T g Z T' l0 n r : idw T g = Some (Z, T') ->
  cfgR l0 n X (tc T *> [0]^^g *> mk6 *> r) = cfgR l0 n (X ++ Z) (tc T' *> r).
Proof.
  intro H. unfold cfgR, CHr. rewrite rs_app.
  destruct T; [|destruct g as [|g]; try discriminate ..]; cbn [idw] in H; inversion H; subst.
  - rewrite rs_app, rs_dgt. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
Lemma zeros_S m (r : side) : [0]^^(S m) *> r = [0]^^m *> 0 >> r.
Proof. rewrite zeros_snoc. reflexivity. Qed.
Lemma ep_t1_g1 l m K r :
  CBr l (S m :: K) [] ([1;0] *> mk6 *> [0;0;0;0] *> r) -[tm]->*
  CHr l K (repeat Tp (S m) ++ [T1; T0; T0]) ([1] *> r).
Proof.
  unfold CBr, CHr. cbn [ls rs].
  change (ls l K <* [1]^^(S m) <* [0]) with ((ls l K <* [1]^^m) <* <[1;0]).
  eapply evstep_trans; [apply (c_m1 (ls l K <* [1]^^m) r)|].
  change ([1;0;0;0;1;1;1;1;1;1;1;1;1;1] *> r) with ([1;0] *> [0;0;1;1;1;1;1;1;1;1;1;1] *> r).
  eapply evstep_trans; [apply desc|].
  rewrite rs_repP. cbn [rs rc]. rewrite zeros_S. cbn [Str_app]. apply evstep_refl.
Qed.
Definition v2W (T : tailT) (g : nat) : option (list rt * tailT * nat) :=
  match T, g with
  | t11, S O => Some ([Tp; Tp; T1], t1, O)
  | t11, 2 => Some (repeat Tp 5 ++ [T1; T0], tE, 4)
  | t11, 3 => Some (repeat Tp 6 ++ [T1; T0], tE, 4)
  | t011, S O => Some ([Tp; Tp; Tp; T1], t1, O)
  | t011, 2 => Some (repeat Tp 6 ++ [T1; T0], tE, 4)
  | t011, 3 => Some (repeat Tp 7 ++ [T1; T0], tE, 4)
  | _, _ => None
  end.
Lemma ep_v2 T g W0 T' c l K r : v2W T g = Some (W0, T', c) ->
  CBr l K [] (tc T *> [0]^^g *> mk6 *> [0]^^c *> r) -[tm]->* CHr l K W0 (tc T' *> r).
Proof.
  intro H. unfold CBr, CHr. destruct T; try discriminate; destruct g as [|[|[|[|g]]]]; try discriminate;
  cbn [v2W] in H; inversion H; subst; cbn [rs repeat app rc tc lpow mk6 Str_app].
  - pose proof (c_m11_1 (ls l K) r) as E. cbn [Str_app] in E. exact E.
  - pose proof (c_m11_2 (ls l K) r) as E. cbn [Str_app] in E. exact E.
  - pose proof (c_m11_3 (ls l K) r) as E. cbn [Str_app] in E. exact E.
  - pose proof (c_m011_1 (ls l K) r) as E. cbn [Str_app] in E. exact E.
  - pose proof (c_m011_2 (ls l K) r) as E. cbn [Str_app] in E. exact E.
  - pose proof (c_m011_3 (ls l K) r) as E. cbn [Str_app] in E. exact E.
Qed.
Lemma v2W_sPO T g W0 T' c : v2W T g = Some (W0, T', c) -> sPO W0.
Proof.
  intro H. destruct T; try discriminate; destruct g as [|[|[|[|g]]]]; try discriminate;
  cbn [v2W] in H; inversion H; subst; eexists; right; reflexivity.
Qed.
Definition omap3 (o : option (list rt)) (T : tailT) (c : nat) : option (list rt * tailT * nat) :=
  match o with Some Y => Some (Y, T, c) | None => None end.
Definition mend (K : list nat) (T : tailT) (g : nat) : option (list rt * tailT * nat) :=
  match T with
  | t1 =>
    match g, K with
    | S O, S m :: K' => omap3 (walk K' (repeat Tp (S m) ++ [T1; T0; T0])) t1 4
    | 2, 2 :: s :: K' => omap3 (walk (3 :: 3 :: S s :: K') [T1]) t1 4
    | 2, S (S (S m)) :: K' => omap3 (walk K' (repeat Tp m ++ [T1; T0; T0])) t1 O
    | 3, 2 :: s :: K' => omap3 (walk (S s :: K') (repeat Tp 3 ++ [T1; T0; T0])) t1 4
    | _, _ => None
    end
  | t11 | t011 => match v2W T g with Some (W0, T', c) => omap3 (walk K W0) T' c | None => None end
  | t0011 =>
    match K with
    | 2 :: s :: K' => match v2W t11 g with Some (W0, T', c) => omap3 (walk (3 :: S s :: K') W0) T' c | None => None end
    | _ => None
    end
  | tE => None
  end.
Definition mcontact (X : list rt) (T : tailT) (g : nat) : option (list rt * tailT * nat) :=
  match X with
  | Tp :: T1 :: W => match sweepE [3] W with End K => mend K T g | _ => None end
  | _ => None
  end.
Lemma omap3_inv o T c Y T' c' : omap3 o T c = Some (Y, T', c') -> o = Some Y /\ T' = T /\ c' = c.
Proof. destruct o; cbn; intro H; inversion H; auto. Qed.
Lemma mend_sound K T g Y T' c l r : mend K T g = Some (Y, T', c) ->
  CBr l K [] (tc T *> [0]^^g *> mk6 *> [0]^^c *> r) -[tm]->* CHr l [] Y (tc T' *> r).
Proof.
  intro H. destruct T; cbn [mend] in H; try discriminate.
  -
    destruct g as [|[|[|[|g]]]]; try discriminate.
    +
      destruct K as [|[|m] K']; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
      eapply evstep_trans; [|apply (walk_soundr _ _ _ _ _ Hw (rep_sPO _ _))].
      cbn [tc lpow app Str_app]. apply (ep_t1_g1 l m K' r).
    +
      destruct K as [|[|[|[|m]]] K']; try discriminate.
      *
        destruct K' as [|s K']; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
        eapply evstep_trans; [|apply (walk_soundr _ _ _ _ _ Hw (rep_sPO 0 _))].
        change (tc t1 *> [0]^^2 *> mk6 *> [0]^^4 *> r) with ([1;0;0] *> mk6 *> [0;0;0;0] *> r).
        eapply evstep_trans; [apply st_merge1|].
        change (CBr l (3 :: S s :: K') [] ([1] *> mk6 *> [0;0;0;0] *> r))
          with (CBr l (3 :: S s :: K') [T0; T0] ([1] *> [0;0;0;0] *> r)).
        eapply evstep_trans; [apply st_T0r|]. eapply evstep_trans; [apply st_T0r|].
        change ([1] *> [0;0;0;0] *> r) with ([1;0;0] *> [0;0] *> r).
        eapply evstep_trans; [apply st_merge1|].
        apply (st_turn1 l (3 :: 3 :: S s :: K') 0 r).
      *
        apply omap3_inv in H as [Hw [-> ->]].
        eapply evstep_trans; [|apply (walk_soundr _ _ _ _ _ Hw (rep_sPO _ _))].
        change (tc t1 *> [0]^^2 *> mk6 *> [0]^^0 *> r) with ([1;0;0] *> mk6 *> r).
        eapply evstep_trans; [apply (st_turn1 l K' m (mk6 *> r))|].
        unfold CHr, mk6. rewrite !rs_app. cbn [rs rc tc Str_app]. apply evstep_refl.
    +
      destruct K as [|[|[|[|m]]] K']; try discriminate. destruct K' as [|s K']; try discriminate.
      apply omap3_inv in H as [Hw [-> ->]].
      eapply evstep_trans; [|apply (walk_soundr _ _ _ _ _ Hw (rep_sPO _ _))].
      change (tc t1 *> [0]^^3 *> mk6 *> [0]^^4 *> r) with ([1;0;0] *> [0] *> mk6 *> [0;0;0;0] *> r).
      eapply evstep_trans; [apply st_merge1|].
      change ([1] *> [0] *> mk6 *> [0;0;0;0] *> r) with ([1;0] *> mk6 *> [0;0;0;0] *> r).
      apply (ep_t1_g1 l 2 (S s :: K') r).
  -
    destruct (v2W t11 g) as [[[W0 T0'] c0]|] eqn:Hv; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
    eapply evstep_trans; [apply (ep_v2 _ _ _ _ _ l K r Hv)|].
    apply (walk_soundr _ _ _ _ _ Hw (v2W_sPO _ _ _ _ _ Hv)).
  -
    destruct (v2W t011 g) as [[[W0 T0'] c0]|] eqn:Hv; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
    eapply evstep_trans; [apply (ep_v2 _ _ _ _ _ l K r Hv)|].
    apply (walk_soundr _ _ _ _ _ Hw (v2W_sPO _ _ _ _ _ Hv)).
  -
    destruct K as [|[|[|[|m]]] K']; try discriminate. destruct K' as [|s K']; try discriminate.
    destruct (v2W t11 g) as [[[W0 T0'] c0]|] eqn:Hv; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
    eapply evstep_trans; [|apply (walk_soundr _ _ _ _ _ Hw (v2W_sPO _ _ _ _ _ Hv))].
    change (tc t0011 *> [0]^^g *> mk6 *> [0]^^c0 *> r) with ([0;0] *> (tc t11 *> [0]^^g *> mk6 *> [0]^^c0 *> r)).
    eapply evstep_trans; [apply st_merge_end|].
    apply (ep_v2 _ _ _ _ _ l _ r Hv).
Qed.
Theorem mcontact_sound X T g Y T' c l0 n r : mcontact X T g = Some (Y, T', c) ->
  cfgR l0 n X (tc T *> [0]^^g *> mk6 *> [0]^^c *> r) -[tm]->+ cfgR l0 (3 + n) Y (tc T' *> r).
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [mcontact] in H; try discriminate.
  destruct (sweepE [3] W) as [K' W' | K |] eqn:Hs; try discriminate.
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [apply (sweepE_end W [3] K _ _ Hs)|].
  apply (mend_sound _ _ _ _ _ _ _ _ H).
Qed.
Lemma walk_some K : forall W, Forall (le 2) K -> nz W = true -> exists Y, walk K W = Some Y.
Proof.
  induction K as [|t K IH]; intros W HF HW; [eexists; reflexivity|].
  inversion HF as [|? ? Ht HF']; subst. cbn [walk]. rewrite HW.
  replace (2 <=? t) with true by (symmetry; apply Nat.leb_le; exact Ht). cbn [andb].
  apply IH; [exact HF'|]. unfold wstep. destruct (t - 2); reflexivity.
Qed.
Lemma end_stack W K : sweepE [3] W = End K -> Forall (le 2) K.
Proof.
  intro H. destruct (sweepE_q_end (0%Z, 1%Z) W [3] K ltac:(repeat constructor) H) as [_ HF]. exact HF.
Qed.
Lemma sweepE_app_aux n : forall W, length W <= n -> forall K K' Z, sweepE K W = End K' -> sweepE K (W ++ Z) = sweepE K' Z.
Proof.
  induction n as [|n IH]; intros W Hlen K K' Z H.
  - destruct W; [|cbn in Hlen; lia]. cbn in H. inversion H; subst. reflexivity.
  - destruct W as [|x W]; [cbn in H; inversion H; subst; reflexivity|].
    destruct x.
    + destruct W as [|y W]; [discriminate|].
      destruct y; cbn [sweepE app] in H |- *.
      * destruct K as [|t K]; [discriminate|]. destruct (3 <=? t); [discriminate|].
        destruct (t =? 2); [|discriminate]. destruct K as [|s K]; [discriminate|].
        apply (IH W); [cbn in Hlen; lia | exact H].
      * apply (IH W); [cbn in Hlen; lia | exact H].
      * destruct K as [|t K]; [discriminate|]. destruct (3 <=? t); [discriminate|].
        destruct (t =? 2); [|discriminate]. destruct K as [|s K]; [discriminate|].
        apply (IH W); [cbn in Hlen; lia | exact H].
    + cbn [sweepE app] in H |- *. apply (IH W); [cbn in Hlen; lia | exact H].
    + cbn [sweepE app] in H |- *. apply (IH W); [cbn in Hlen; lia | exact H].
Qed.
Lemma sweepE_app W K K' Z : sweepE K W = End K' -> sweepE K (W ++ Z) = sweepE K' Z.
Proof. apply (sweepE_app_aux (length W) W (le_n _)). Qed.
Theorem mcontact_t1_g2 W K : sweepE [3] W = End K ->
  mcontact (Tp :: T1 :: W) t1 2 = roundT (Tp :: T1 :: W ++ [Tp; T1; T0]) t1.
Proof.
  intro Hs. pose proof (end_stack W K Hs) as HF. cbn [mcontact roundT]. rewrite Hs, (sweepE_app W [3] K _ Hs).
  destruct K as [|t K]; [reflexivity|]. inversion HF as [|? ? Ht HF']; subst.
  destruct t as [|[|[|m]]]; try lia.
  - destruct K as [|s K]; reflexivity.
  - cbn [mend sweepE Nat.leb]. replace (S (S (S m)) - 3) with m by lia. cbn [app].
    destruct (walk K _); reflexivity.
Qed.
Theorem t1_g0_round X Y T' c l0 n r : roundT (X ++ [T0; T0]) t1 = Some (Y, T', c) ->
  cfgR l0 n X (tc t1 *> [0]^^0 *> mk6 *> [0]^^c *> r) -[tm]->+ cfgR l0 (3 + n) Y (tc T' *> r).
Proof.
  intro H. rewrite (mark_ident X t1 O [T0;T0] t1 l0 n ([0]^^c *> r) eq_refl). apply roundT_sound. exact H.
Qed.
Lemma qf_repTp k A p : qf (repeat Tp k ++ A) p = shiftq (Z.of_nat k * (1 - snd (qf A p))) (qf A p).
Proof.
  induction k as [|k IH]; cbn [repeat app].
  - unfold shiftq. destruct (qf A p); cbn. f_equal; ring.
  - change (qf (Tp :: repeat Tp k ++ A) p) with (qstep Tp (qf (repeat Tp k ++ A) p)). rewrite IH.
    rewrite Nat2Z.inj_succ. unfold shiftq, qstep. destruct (qf A p) as [q e]. simpl fst. simpl snd. f_equal. ring.
Qed.
Lemma QT_end W K p : sweepE [3] W = End K -> qf (Tp :: T1 :: W) p = qf (Tp :: dec K) p.
Proof.
  intro Hs. destruct (sweepE_q_end p W [3] K ltac:(repeat constructor) Hs) as [HV _].
  unfold VBp in HV. rewrite app_nil_r in HV. rewrite HV. reflexivity.
Qed.
Lemma qf_T0T0 : qf [T0; T0] (0%Z, 1%Z) = (0%Z, 4%Z). Proof. reflexivity. Qed.
Lemma shq a b p : shiftq a (shiftq b p) = shiftq (a + b) p.
Proof. unfold shiftq. destruct p; cbn. f_equal. ring. Qed.
Theorem mcontact_q_t1 X g Y T' c : mcontact X t1 g = Some (Y, T', c) ->
  QT Y T' = shiftq (match g with S O => 18 | 2%nat => -9 | _ => 12 end)%Z (QT (X ++ [T0; T0]) t1).
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [mcontact] in H; try discriminate.
  destruct (sweepE [3] W) as [K' W' | K |] eqn:Hs; try discriminate.
  pose proof (end_stack W K Hs) as HF.
  unfold QT. change (pT t1) with (0%Z, 1%Z).
  change (Tp :: T1 :: W ++ [T0; T0]) with ((Tp :: T1 :: W) ++ [T0; T0]). rewrite qf_app, (QT_end W K _ Hs), qf_T0T0.
  cbn [mend] in H. destruct g as [|[|[|[|g]]]]; try discriminate.
  - destruct K as [|[|m] K']; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
    inversion HF as [|? ? Ht HF']; subst.
    rewrite (walk_qp _ _ _ _ Hw (rep_sPO _ _)). unfold VHp. change (pT t1) with (0%Z, 1%Z).
    rewrite dec_cons. apply (qf_ctx (Tp :: dec K')).
    replace (tl0 (repeat Tp (S m) ++ [T1; T0; T0])) with (repeat Tp m ++ [T1; T0; T0]) by reflexivity.
    destruct (scases (S m) Ht) as [Hm | [k Hk]].
    + injection Hm as ->. reflexivity.
    + rewrite Hk, Dt3k. replace m with (2 + k) by lia. rewrite (qf_repTp (2 + k)), (qf_repTp k).
      unfold shiftq. cbn [qf fold_right qstep fst snd]. f_equal; lia.
  - assert (H2 : mcontact (Tp :: T1 :: W) t1 2 = Some (Y, T', c)) by (cbn [mcontact]; rewrite Hs; exact H).
    rewrite (mcontact_t1_g2 W K Hs) in H2. pose proof (roundT_q _ _ _ _ _ H2) as HQ. unfold QT in HQ. rewrite HQ.
    change (pT t1) with (0%Z, 1%Z).
    change (Tp :: T1 :: W ++ [Tp; T1; T0]) with ((Tp :: T1 :: W) ++ [Tp; T1; T0]).
    rewrite qf_app, (QT_end W K _ Hs).
    change (qf [Tp; T1; T0] (0%Z, 1%Z)) with (shiftq (-6) (0%Z, 4%Z)). rewrite qf_shift, shq. reflexivity.
  - destruct K as [|[|[|[|m]]] K']; try discriminate. destruct K' as [|s K']; try discriminate.
    apply omap3_inv in H as [Hw [-> ->]].
    assert (Hs2 : 2 <= s) by (inversion HF as [|? ? _ HF']; inversion HF'; assumption).
    rewrite (walk_qp _ _ _ _ Hw (rep_sPO _ _)). unfold VHp. change (pT t1) with (0%Z, 1%Z).
    rewrite !dec_cons. rewrite <- !app_assoc. apply (qf_ctx (Tp :: dec K')).
    cbn [tl0 repeat app].
    destruct (scases s Hs2) as [-> | [k ->]].
    + reflexivity.
    + change (S (3 + k)) with (4 + k). rewrite Dt4k, Dt3k. rewrite <- !app_assoc. cbn [app Dt Nat.eqb].
      rewrite !(qf_repTp k).
      unfold shiftq. cbn [qf fold_right qstep fst snd]. f_equal; lia.
Qed.
Fixpoint goodB (K : list nat) : Prop :=
  match K with [] => False | [b] => 3 <= b | t :: K' => 2 <= t /\ goodB K' end.
Lemma goodB_cons t K : 2 <= t -> goodB K -> goodB (t :: K).
Proof. intros Ht HK. destruct K; [contradiction | split; assumption]. Qed.
Lemma sweepE_goodB_aux n : forall W, length W <= n -> forall K K', goodB K -> sweepE K W = End K' -> goodB K'.
Proof.
  induction n as [|n IH]; intros W Hlen K K' HK H.
  - destruct W; [|cbn in Hlen; lia]. cbn in H. inversion H; subst. exact HK.
  - destruct W as [|x W]; [cbn in H; inversion H; subst; exact HK|].
    destruct x.
    + destruct W as [|y W]; [discriminate|].
      destruct y; cbn [sweepE] in H.
      * destruct K as [|t K]; [discriminate|]. destruct (3 <=? t); [discriminate|].
        destruct (t =? 2) eqn:E2; [|discriminate]. apply Nat.eqb_eq in E2; subst.
        destruct K as [|s K]; [discriminate|].
        refine (IH W ltac:(cbn in Hlen; lia) _ _ _ H).
        destruct K as [|u K].
        -- cbn in HK. destruct HK as [_ HK]. cbn. lia.
        -- cbn in HK |- *. destruct HK as [_ [Hs HK]]. repeat split; try lia. exact HK.
      * refine (IH W ltac:(cbn in Hlen; lia) _ _ _ H). apply goodB_cons; [lia | exact HK].
      * destruct K as [|t K]; [discriminate|]. destruct (3 <=? t); [discriminate|].
        destruct (t =? 2) eqn:E2; [|discriminate]. apply Nat.eqb_eq in E2; subst.
        destruct K as [|s K]; [discriminate|].
        refine (IH W ltac:(cbn in Hlen; lia) _ _ _ H).
        destruct K as [|u K].
        -- cbn in HK. destruct HK as [_ HK]. cbn. lia.
        -- cbn in HK |- *. destruct HK as [_ [Hs HK]]. repeat split; try lia. exact HK.
    + cbn [sweepE] in H. refine (IH W ltac:(cbn in Hlen; lia) _ _ _ H). apply goodB_cons; [lia | exact HK].
    + cbn [sweepE] in H. refine (IH W ltac:(cbn in Hlen; lia) _ _ _ H). apply goodB_cons; [lia | exact HK].
Qed.
Lemma goodB_tl t u K : goodB (t :: u :: K) -> goodB (u :: K).
Proof. intros [_ H]. exact H. Qed.
Lemma goodB_split K : goodB K -> exists Kt b, K = Kt ++ [b] /\ Forall (le 2) Kt /\ 3 <= b.
Proof.
  induction K as [|t K IH]; [contradiction|]. intro H. destruct K as [|u K].
  - exists (@nil nat), t. cbn in H. auto.
  - destruct H as [Ht H]. destruct (IH H) as [Kt [b [E [HF Hb]]]]. exists (t :: Kt), b.
    rewrite E. auto.
Qed.
Lemma bodyA_dec2 K w : Forall (le 2) K -> bodyA w = true -> bodyA (dec K ++ w) = true.
Proof.
  revert w; induction K as [|t K IH]; intros w HF Hw; [exact Hw|].
  inversion HF as [|? ? Ht HF']; subst. cbn [dec]. rewrite <- app_assoc. apply IH; [exact HF'|].
  destruct (scases t Ht) as [-> | [k ->]]; [exact Hw|]. rewrite Dt3k. rewrite <- app_assoc.
  apply bodyA_rep. exact Hw.
Qed.
Lemma bodyA_tl0_rep m w : bodyA w = true -> bodyA (tl0 (repeat Tp m ++ T1 :: w)) = true.
Proof. intro H. destruct m; cbn [repeat app tl0 bodyA]; [exact H | apply bodyA_rep; exact H]. Qed.
Lemma walk_good K W Y : goodB K -> sPO W -> bodyA (tl0 W) = true -> walk K W = Some Y ->
  LangA Y = true \/ (exists Y', Y = Tp :: Tp :: Y') \/ (exists Y', Y = T1 :: Y').
Proof.
  intros HK HS HW Hw. destruct (goodB_split K HK) as [Kt [b [-> [HF Hb]]]].
  rewrite (walk_exact Kt b W HF Hb) in Hw by (destruct HS as [W'' [-> | ->]]; eexists; eauto).
  inversion Hw; subst. rewrite dec_app. cbn [dec app].
  destruct (scases b ltac:(lia)) as [-> | [k ->]]; [lia|]. rewrite Dt3k.
  destruct k as [|k].
  - left. cbn [repeat app LangA]. apply bodyA_dec2; assumption.
  - right; left. eexists. reflexivity.
Qed.
Ltac goodtac := match goal with
  | HK : goodB ?K |- goodB ?K => exact HK
  | HK : goodB (_ :: ?u :: ?K) |- goodB (?u :: ?K) => exact (goodB_tl _ _ _ HK)
  | HK : goodB (_ :: _ :: ?K') |- goodB _ =>
      destruct K' as [|u K']; cbn in HK |- *; [lia | destruct HK as [_ [? HK]]; repeat split; try lia; exact HK]
  end.
Ltac spotac := first [apply rep_sPO | eexists; left; reflexivity | eexists; right; reflexivity].
Ltac bodtac := first [reflexivity | apply bodyA_tl0_rep; reflexivity].
Theorem mcontact_lang X T g Y T' c : mcontact X T g = Some (Y, T', c) ->
  (LangA Y = true \/ (exists Y', Y = Tp :: Tp :: Y') \/ (exists Y', Y = T1 :: Y')) /\ (T' = t1 \/ T' = tE) /\ (c = O \/ c = 4).
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [mcontact] in H; try discriminate.
  destruct (sweepE [3] W) as [K' W' | K |] eqn:Hs; try discriminate.
  assert (HK : goodB K) by (apply (sweepE_goodB_aux (length W) W (le_n _) [3] K ltac:(cbn; lia) Hs)).
  destruct T; cbn [mend] in H; try discriminate.
  - destruct g as [|[|[|[|g]]]]; try discriminate.
    + destruct K as [|[|m] K']; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
      split; [|auto]. destruct K' as [|u K'].
      * cbn in Hw. inversion Hw; subst. right; left. destruct m; [cbn in HK; lia|]. eexists; reflexivity.
      * refine (walk_good _ _ _ _ _ _ Hw); [goodtac | spotac | bodtac].
    + destruct K as [|[|[|[|m]]] K']; try discriminate.
      * destruct K' as [|s K']; try discriminate. apply omap3_inv in H as [Hw [-> ->]]. split; [|auto].
        refine (walk_good _ _ _ _ _ _ Hw); [goodtac | spotac | bodtac].
      * apply omap3_inv in H as [Hw [-> ->]]. split; [|auto]. destruct K' as [|u K'].
        -- cbn in Hw. inversion Hw; subst. destruct m as [|[|m]]; [right; right; eexists; reflexivity | left; reflexivity | right; left; eexists; reflexivity].
        -- refine (walk_good _ _ _ _ _ _ Hw); [goodtac | spotac | bodtac].
    + destruct K as [|[|[|[|m]]] K']; try discriminate. destruct K' as [|s K']; try discriminate.
      apply omap3_inv in H as [Hw [-> ->]]. split; [|auto].
      refine (walk_good _ _ _ _ _ _ Hw); [goodtac | spotac | bodtac].
  - destruct (v2W t11 g) as [[[W0 T0'] c0]|] eqn:Hv; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
    destruct g as [|[|[|[|g]]]]; cbn [v2W] in Hv; inversion Hv; subst; (split; [|auto]);
      (refine (walk_good _ _ _ _ _ _ Hw); [goodtac | spotac | bodtac]).
  - destruct (v2W t011 g) as [[[W0 T0'] c0]|] eqn:Hv; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
    destruct g as [|[|[|[|g]]]]; cbn [v2W] in Hv; inversion Hv; subst; (split; [|auto]);
      (refine (walk_good _ _ _ _ _ _ Hw); [goodtac | spotac | bodtac]).
  - destruct K as [|[|[|[|m]]] K']; try discriminate. destruct K' as [|s K']; try discriminate.
    destruct (v2W t11 g) as [[[W0 T0'] c0]|] eqn:Hv; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
    assert (HK' : goodB (3 :: S s :: K')).
    { destruct K' as [|u K']; cbn in HK |- *; [lia|]. destruct HK as [_ [Hs' HK]]. repeat split; try lia. exact HK. }
    destruct g as [|[|[|[|g]]]]; cbn [v2W] in Hv; inversion Hv; subst; (split; [|auto]);
      (refine (walk_good _ _ _ _ _ _ Hw); [goodtac | spotac | bodtac]).
Qed.
Definition mk1 (X : list rt) (g : nat) : option (list rt * tailT * nat) :=
  match g with O => roundT (X ++ [T0; T0]) t1 | _ => mcontact X t1 g end.
Definition dq1 (g : nat) : Z := match g with O => -3 | S O => 18 | 2%nat => -9 | _ => 12 end.
Lemma goodB_end W K : sweepE [3] W = End K -> goodB K.
Proof. intro Hs. apply (sweepE_goodB_aux (length W) W (le_n _) [3] K ltac:(cbn; lia) Hs). Qed.
Theorem marker_t1 W K g l0 n r : sweepE [3] W = End (2 :: K) -> g <= 3 ->
  exists Y, mk1 (Tp :: T1 :: W) g = Some (Y, t1, 4) /\
    cfgR l0 n (Tp :: T1 :: W) (tc t1 *> [0]^^g *> mk6 *> [0]^^4 *> r) -[tm]->+ cfgR l0 (3 + n) Y (tc t1 *> r) /\
    QT Y t1 = shiftq (dq1 g) (QT ((Tp :: T1 :: W) ++ [T0; T0]) t1) /\
    (LangA Y = true \/ (exists Y', Y = Tp :: Tp :: Y') \/ (exists Y', Y = T1 :: Y')).
Proof.
  intros Hs Hg. pose proof (end_stack W _ Hs) as HF. pose proof (goodB_end W _ Hs) as HK.
  destruct K as [|s K]; [cbn in HK; lia|].
  assert (HFs : Forall (le 2) (s :: K)) by (inversion HF; assumption).
  destruct g as [|g].
  -
    assert (HR : exists Y, roundT ((Tp :: T1 :: W) ++ [T0; T0]) t1 = Some (Y, t1, 4)).
    { cbn [app roundT]. rewrite (sweepE_app W [3] _ _ Hs). cbn [sweepE endT Nat.leb Nat.eqb].
      destruct (walk_some (3 :: 2 :: s :: K) [T1] ltac:(repeat constructor; try lia; inversion HFs; auto) eq_refl)
        as [Y HY].
      exists Y. rewrite HY. reflexivity. }
    destruct HR as [Y HR]. exists Y. split; [exact HR|]. split; [apply (t1_g0_round _ _ _ _ l0 n r HR)|].
    split; [apply (roundT_q _ _ _ _ _ HR)|].
    cbn [app roundT] in HR. rewrite (sweepE_app W [3] _ _ Hs) in HR. cbn [sweepE endT Nat.leb Nat.eqb] in HR.
    destruct (walk (3 :: 2 :: s :: K) [T1]) as [Y'|] eqn:Hw; inversion HR; subst.
    refine (walk_good _ _ _ _ _ _ Hw); [| eexists; left; reflexivity | reflexivity].
    destruct K as [|u K]; cbn in HK |- *; [lia|]. destruct HK as [_ [? HK]]. repeat split; try lia. exact HK.
  - assert (HM : exists Y, mcontact (Tp :: T1 :: W) t1 (S g) = Some (Y, t1, 4)).
    { cbn [mcontact]. rewrite Hs. cbn [mend].
      destruct g as [|[|[|g]]]; [| | |lia]; cbn [mend].
      - destruct (walk_some (s :: K) (repeat Tp 2 ++ [T1; T0; T0]) HFs eq_refl) as [Y HY]. exists Y. rewrite HY. reflexivity.
      - destruct (walk_some (3 :: 3 :: S s :: K) [T1] ltac:(repeat constructor; try lia; inversion HFs; auto) eq_refl)
          as [Y HY]. exists Y. rewrite HY. reflexivity.
      - destruct (walk_some (S s :: K) (repeat Tp 3 ++ [T1; T0; T0]) ltac:(constructor; inversion HFs; auto) eq_refl)
          as [Y HY]. exists Y. rewrite HY. reflexivity. }
    destruct HM as [Y HM]. exists Y. split; [destruct g; exact HM|].
    split; [apply (mcontact_sound _ _ _ _ _ _ l0 n r HM)|].
    split; [rewrite (mcontact_q_t1 _ _ _ _ _ HM); destruct g as [|[|[|g]]]; reflexivity|].
    apply (mcontact_lang _ _ _ _ _ _ HM).
Qed.
Lemma cfgR_is_cfgr_w l0 n X r : cfgR l0 n X r = lin3w_wipe.cfgr l0 n X r.
Proof. reflexivity. Qed.

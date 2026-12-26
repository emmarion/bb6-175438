From BusyCoq Require BB62.
From L3 Require lin3c3_marker lin3e0_fastphi lin3m2_rcfg lin3m3_ovf lin3r4_win lin3s3_contact lin3s5_absorb lin3s6_kd lin3s8_absorb.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s10_phi lin3s10_core lin3s10_lm lin3s11_tape lin3s11_frame lin3s11_abs lin3s10_abs lin3s14_rbase.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Fixpoint lenGe (n : nat) (L : list run) : bool :=
  match n with O => true | S n' => match L with [] => false | _ :: L' => lenGe n' L' end end.
Lemma pushn_ne b n R : R <> [] -> pushn b n R <> [].
Proof.
  intro H. destruct n as [|p]; [exact H|]. destruct R as [|[b' k] R]; [congruence|]. cbn.
  destruct (sym_eqb b b'); discriminate.
Qed.
Definition contactG (v : lmv) : bool := lenGe 4 (vR v).
Theorem contact_local : LocalV try_contact_v contactG.
Proof.
  intros v c c2 c' k X Hg H. unfold contactG in Hg. unfold try_contact_v in H |- *. cbn [vapp vT vR vX vL0 vn].
  destruct (vR v) as [|[[] g] [|[[] m] [|[[] Hh] [|r Rt]]]]; cbn in Hg; try discriminate.
  cbn [app]. destruct (N.eqb m 6 && N.leb g 8)%bool; [|discriminate].
  destruct (lin3c3_marker.mcontact (vX v) (vT v) (N.to_nat g)) as [[[Y T'] cc]|]; [|discriminate].
  destruct (N.of_nat cc <=? Hh)%N; [|discriminate].
  injection H as <- <-. rewrite lm_out_app, <- (pushn_app _ _ (r :: Rt) X) by congruence. reflexivity.
Qed.
Definition try_contact_s : smac := liftV try_contact_v contactG.
Theorem try_contact_s_sound : SMSound try_contact_s.
Proof. exact (liftV_sound _ _ _ lin3s3_contact.try_contact_sound try_contact_v_eq contact_local). Qed.
Definition deathG (v : lmv) : bool := lenGe 2 (vR v).
Lemma deathRuns_app y KdP n P Rt X : Rt <> [] ->
  lin3m2_rcfg.deathRuns y KdP n P (Rt ++ X) = lin3m2_rcfg.deathRuns y KdP n P Rt ++ X.
Proof.
  intro HR. unfold lin3m2_rcfg.deathRuns. rewrite (pushn_app _ _ Rt X HR). cbn [app].
  rewrite <- app_assoc. reflexivity.
Qed.
Theorem death3_local : LocalV try_death3_v deathG.
Proof.
  intros v c c2 c' k X Hg H. unfold deathG in Hg. unfold try_death3_v, death_quick_v, try_deathK_v in H |- *.
  cbn [vapp vT vR vX vL0 vn vP vmem].
  destruct (vR v) as [|[[] g] [|r Rt]]; cbn in Hg; try discriminate; cbn [app] in *.
  destruct (negb _); [discriminate|].
  destruct (vmem v && tail_eqb (vT v) t1)%bool; [|discriminate].
  destruct (Z.leb _ _); [|discriminate].
  injection H as <- <-. rewrite (deathRuns_app _ _ _ _ (r :: Rt) X) by congruence. reflexivity.
Qed.
Definition try_death3_s : smac := liftV try_death3_v deathG.
Theorem try_death3_s_sound : SMSound try_death3_s.
Proof. exact (liftV_sound _ _ _ lin3s6_kd.try_death3_sound try_death3_v_eq death3_local). Qed.
Definition bcovfG (v : lmv) : bool := lenGe 2 (vR v).
Theorem bcovf_local : LocalV try_bcovf_v bcovfG.
Proof.
  intros v c c2 c' k X Hg H. unfold bcovfG in Hg. unfold try_bcovf_v in H |- *.
  cbn [vapp vT vR vX vL0 vn vDg vdec vphi].
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try discriminate.
  destruct (_ && _)%bool; [|discriminate].
  destruct (vR v) as [|[[] g] [|r Rt]]; cbn in Hg; try discriminate; cbn [app lin3m3_ovf.blankfix] in *.
  destruct (usedOvC Pb rho <=? g)%N; [|discriminate].
  injection H as <- <-. cbn [appR]. rewrite (pushn_app _ _ (r :: Rt) X) by congruence.
  rewrite app_comm_cons, app_assoc. reflexivity.
Qed.
Definition try_bcovf_s : smac := liftV try_bcovf_v bcovfG.
Theorem try_bcovf_s_sound : SMSound try_bcovf_s.
Proof. exact (liftV_sound _ _ _ lin3m3_ovf.try_bcovf_sound try_bcovf_v_eq bcovf_local). Qed.
Lemma wordW_app cnt : forall R W R'' X, lin3r4_win.wordW cnt R = Some W -> strip W R = Some R'' -> R'' <> [] ->
  lin3r4_win.wordW cnt (R ++ X) = Some W.
Proof.
  induction cnt as [|c IH]; intros R W R'' X H Hs HN.
  - destruct R as [|[[] z] R']; cbn in H.
    + injection H as <-. cbn in Hs. injection Hs as <-. congruence.
    + cbn [app lin3r4_win.wordW]. destruct (lin3r4_win.WROOM <=? z)%N; [exact H|discriminate].
    + discriminate.
  - destruct R as [|[b z] R']; cbn in H.
    + injection H as <-. cbn in Hs. injection Hs as <-. congruence.
    + cbn [app lin3r4_win.wordW].
      assert (Hc : forall W', lin3r4_win.wordW c R' = Some W' -> W = (b, z) :: W' ->
                   option_map (cons (b, z)) (lin3r4_win.wordW c (R' ++ X)) = Some W).
      { intros W' E1 E2. subst W. cbn [strip] in Hs.
        replace (sym_eqb b b && N.eqb z z)%bool with true in Hs by (destruct b; cbn; rewrite N.eqb_refl; reflexivity).
        rewrite (IH R' W' R'' X E1 Hs HN). reflexivity. }
      destruct b.
      * destruct (lin3r4_win.WROOM <=? z)%N; [exact H|].
        destruct (lin3r4_win.wordW c R') as [W'|] eqn:E1; cbn in H; [|discriminate]. injection H as <-. apply (Hc W'); reflexivity.
      * destruct (lin3r4_win.wordW c R') as [W'|] eqn:E1; cbn in H; [|discriminate]. injection H as <-. apply (Hc W'); reflexivity.
Qed.
Definition winG (v : lmv) : bool :=
  match lin3r4_win.wordW lin3r4_win.WRUNS (vR v) with
  | Some W => match strip W (vR v) with
              | Some ((S0, z) :: _ :: _) => (lin3r4_win.WROOM <=? z)%N
              | _ => false
              end
  | None => false
  end.
Local Opaque L3.lin3r4_win.wtry L3.lin3r4_win.wordW L3.lin3r4_win.wguard.
Theorem win_local : LocalV try_win_v winG.
Proof.
  intros v c c2 c' k X Hg H. unfold winG in Hg. unfold try_win_v in H |- *. cbn [vapp vT vR vX vL0 vn vDg].
  destruct (vDg v) as [|[|[|[]]] Ds]; try discriminate.
  destruct (lin3r4_win.wordW lin3r4_win.WRUNS (vR v)) as [W|] eqn:EW; [|discriminate].
  destruct (strip W (vR v)) as [R''|] eqn:ES; [|discriminate].
  destruct R'' as [|[[] z] [|r2 R2]]; try discriminate.
  rewrite (wordW_app _ _ _ _ X EW ES) by congruence.
  destruct (lin3r4_win.wguard W (2 :: Ds) (vT v)); [|discriminate].
  rewrite (strip_app _ _ _ X ES).
  destruct (lin3r4_win.wtry _ _ _ _ _) as [[[U x] [[[[K Ld'] T'] z'] k']]|]; [|discriminate].
  match type of H with context [rest_take ?a ?b] =>
    revert H; destruct (rest_take a b) as [R3|] eqn:ER; intro H; [|discriminate] end.
  assert (HR3 : R3 <> []).
  { unfold rest_take in ER. match type of ER with context [(?u <=? z)%N] => destruct (u <=? z)%N end.
    - injection ER as <-. apply pushn_ne. discriminate.
    - discriminate. }
  rewrite (rest_take_app _ _ _ X ER HR3).
  injection H as <- <-. rewrite lm_out_app, (pushn_app _ _ R3 X HR3). reflexivity.
Qed.
Local Transparent L3.lin3r4_win.wtry L3.lin3r4_win.wordW L3.lin3r4_win.wguard.
Definition try_win_s : smac := liftV try_win_v winG.
Theorem try_win_s_sound : SMSound try_win_s.
Proof. exact (liftV_sound _ _ _ lin3r4_win.try_win_sound try_win_v_eq win_local). Qed.
Lemma lenGe_spec n : forall L, lenGe n L = true <-> (n <= length L)%nat.
Proof.
  induction n as [|n IH]; intro L; cbn [lenGe]; [split; [lia|reflexivity]|].
  destruct L as [|x L]; cbn [length]; [split; [discriminate|lia]|]. rewrite IH. lia.
Qed.
Lemma pushn_len b n L : (length (pushn b n L) <= S (length L))%nat.
Proof.
  destruct n as [|p]; cbn; [lia|]. destruct L as [|[b' k] L]; [destruct b; cbn; lia|].
  destruct (sym_eqb b b'); cbn; lia.
Qed.
Lemma absFC_app Fm a0 R X : lenGe 4 R = true ->
  absFC Fm a0 (R ++ X) = match absFC Fm a0 R with Some (i, F2, s2, a2, R2) => Some (i, F2, s2, a2, R2 ++ X) | None => None end.
Proof.
  intro Hg. destruct a0 as [[[[LP xm] rho] Dv] b]. unfold absFC.
  destruct (lin3s8_absorb.famPT Fm); [|reflexivity].
  destruct R as [|[b1 G] [|[b2 m] [|[b3 Hh] [|r R']]]]; cbn in Hg; try discriminate. cbn [app].
  destruct b1; [|reflexivity]. destruct b2; [reflexivity|]. destruct b3; [|reflexivity].
  destruct (_ && _)%bool; [|reflexivity].
  destruct (fastStep8L _ _ _ _ _) as [[[k1 rho2] D2]|]; [|reflexivity].
  rewrite (pushn_app _ _ (r :: R') X) by congruence. reflexivity.
Qed.
Lemma absFC_len Fm a0 R i F2 s2 a2 R2 : absFC Fm a0 R = Some (i, F2, s2, a2, R2) -> (length R2 + 2 <= length R)%nat.
Proof.
  destruct a0 as [[[[LP xm] rho] Dv] b]. unfold absFC.
  destruct (lin3s8_absorb.famPT Fm); [|discriminate].
  destruct R as [|[[] G] [|[[] m] [|[[] Hh] R']]]; try discriminate.
  destruct (_ && _)%bool; [|discriminate].
  destruct (fastStep8L _ _ _ _ _) as [[[k1 rho2] D2]|]; [|discriminate].
  intro H. injection H as _ _ _ _ <-. pose proof (pushn_len S0 (Hh - 4) R'). cbn [length]. lia.
Qed.
Lemma absOC_app Fm a R X : lenGe 4 R = true ->
  absOC Fm a (R ++ X) = match absOC Fm a R with Some (i, F2, s2, a2, R2) => Some (i, F2, s2, a2, R2 ++ X) | None => None end.
Proof. intro Hg. destruct a as [a0|]; [apply absFC_app, Hg|reflexivity]. Qed.
Lemma absOC_len Fm a R i F2 s2 a2 R2 : absOC Fm a R = Some (i, F2, s2, a2, R2) -> (length R2 + 2 <= length R)%nat.
Proof. destruct a as [a0|]; [apply absFC_len|discriminate]. Qed.
Lemma absorbStep3C_app fu F s PS dh R X : lenGe 4 R = true ->
  absorbStep3C fu F s PS dh (R ++ X) =
  match absorbStep3C fu F s PS dh R with Some (i, F2, s2, P2, d2, R2) => Some (i, F2, s2, P2, d2, R2 ++ X) | None => None end.
Proof.
  intro Hg. unfold absorbStep3C.
  destruct R as [|[b1 G] [|[b2 m] [|[b3 Hh] [|r R']]]]; cbn in Hg; try discriminate. cbn [app].
  destruct b1; [|reflexivity]. destruct b2; [reflexivity|]. destruct b3; [|reflexivity].
  destruct (N.eqb m 6); [|reflexivity].
  destruct (jumpF3C fu F s G PS dh) as [k PSk]. cbv zeta.
  destruct (_ && _ && _)%bool; [|reflexivity].
  destruct (lin3c3_marker.mcontact _ _ _) as [[[Y T'] c]|]; [|reflexivity].
  destruct (N.leb (N.of_nat c) Hh); [|reflexivity].
  destruct (canonPC _ _ _ _ _) as [[[[F2 s2] PS2] cr']|]; [|reflexivity].
  rewrite (pushn_app _ _ (r :: R') X) by congruence. reflexivity.
Qed.
Lemma absorbStep3C_len fu F s PS dh R i F2 s2 P2 d2 R2 :
  absorbStep3C fu F s PS dh R = Some (i, F2, s2, P2, d2, R2) -> (length R2 + 2 <= length R)%nat.
Proof.
  unfold absorbStep3C. destruct R as [|[[] G] [|[[] m] [|[[] Hh] R']]]; try discriminate.
  destruct (N.eqb m 6); [|discriminate].
  destruct (jumpF3C fu F s G PS dh) as [k PSk]. cbv zeta.
  destruct (_ && _ && _)%bool; [|discriminate].
  destruct (lin3c3_marker.mcontact _ _ _) as [[[Y T'] c]|]; [|discriminate].
  destruct (N.leb (N.of_nat c) Hh); [|discriminate].
  destruct (canonPC _ _ _ _ _) as [[[[F3 s3] PS2] cr']|]; [|discriminate].
  intro H. injection H as _ _ _ _ _ <-. pose proof (pushn_len S0 (Hh - N.of_nat c) R'). cbn [length]. lia.
Qed.
Lemma absLoop_len fu fuel : forall Fm s a n R st F' s' n' R' st',
  absorbLoop8D fu fuel Fm s a n R st = (F', s', n', R', st') -> (length R' <= length R)%nat.
Proof.
  induction fuel as [|f IH]; intros Fm s a n R st F' s' n' R' st' H; cbn [absorbLoop8D] in H.
  - injection H as _ _ _ <- _. lia.
  - destruct (absOC Fm a R) as [[[[[inc F2] s2] a2] R2]|] eqn:E1.
    + pose proof (absOC_len _ _ _ _ _ _ _ _ E1). pose proof (IH _ _ _ _ _ _ _ _ _ _ _ H). lia.
    + destruct (absorbStep3C fu Fm s (phiFNC Fm s) ((-2)%Z, 0%Z) R) as [[[[[[inc F2] s2] x] y] R2]|] eqn:E2.
      * pose proof (absorbStep3C_len _ _ _ _ _ _ _ _ _ _ _ _ E2). pose proof (IH _ _ _ _ _ _ _ _ _ _ _ H). lia.
      * injection H as _ _ _ <- _. lia.
Qed.
Theorem absLoop_app fu fuel : forall Fm s a n R st F' s' n' R' st' X,
  absorbLoop8D fu fuel Fm s a n R st = (F', s', n', R', st') -> lenGe 4 R' = true ->
  absorbLoop8D fu fuel Fm s a n (R ++ X) st = (F', s', n', R' ++ X, st').
Proof.
  induction fuel as [|f IH]; intros Fm s a n R st F' s' n' R' st' X H HR'.
  - cbn [absorbLoop8D] in *. injection H as <- <- <- <- <-. reflexivity.
  - assert (HR : lenGe 4 R = true).
    { apply lenGe_spec. apply lenGe_spec in HR'. pose proof (absLoop_len _ _ _ _ _ _ _ _ _ _ _ _ _ H). lia. }
    cbn [absorbLoop8D] in *. rewrite (absOC_app _ _ _ X HR).
    destruct (absOC Fm a R) as [[[[[inc F2] s2] a2] R2]|] eqn:E1.
    + exact (IH _ _ _ _ _ _ _ _ _ _ _ X H HR').
    + rewrite (absorbStep3C_app _ _ _ _ _ _ X HR).
      destruct (absorbStep3C fu Fm s (phiFNC Fm s) ((-2)%Z, 0%Z) R) as [[[[[[inc F2] s2] x] y] R2]|] eqn:E2.
      * exact (IH _ _ _ _ _ _ _ _ _ _ _ X H HR').
      * injection H as <- <- <- <- <-. reflexivity.
Qed.
Definition absR (fu fuel : nat) (v : lmv) : option (rcfg * N) :=
  match vdec v with
  | Some (Fm, sm) =>
    if (famOKb Fm && N.leb sm (lin3e0_fastphi.maxSNW Fm))%bool then
    let PS := phiv (vphi v) Fm sm in
    if (list_nat_eqb (vDg v) (fst PS) && tail_eqb (vT v) (snd PS))%bool then
      match absorbLoop8D fu fuel Fm sm (anaAC Fm sm) (vn v) (vR v) 0 with
      | (F', s', n', R', O) => None
      | (F', s', n', R', S _) =>
        if lenGe 4 R' then let PS' := phiFNC F' s' in Some (lm_out (vL0 v) n' (enc (fst PS')) (snd PS') R', 0%N)
        else None
      end
    else None
    else None
  | None => None
  end.
Theorem absR_local fu fuel v c2 c' k X : absR fu fuel v = Some (c', k) ->
  try_absorb8F_w fu fuel (vapp v X) c2 = Some (appR c' X, k).
Proof.
  unfold absR, try_absorb8F_w. cbn [vapp vdec vphi vDg vT vn vR vL0].
  destruct (vdec v) as [[Fm sm]|]; [|discriminate].
  destruct (_ && _)%bool; [|discriminate]. cbv zeta. destruct (_ && _)%bool; [|discriminate].
  destruct (absorbLoop8D fu fuel Fm sm (anaAC Fm sm) (vn v) (vR v) 0) as [[[[F' s'] n'] R'] st] eqn:EL.
  destruct st as [|st]; [discriminate|].
  destruct (lenGe 4 R') eqn:HR; [|discriminate].
  rewrite (absLoop_app _ _ _ _ _ _ _ _ _ _ _ _ _ X EL HR).
  intro H. injection H as <- <-. rewrite lm_out_app. reflexivity.
Qed.
Definition try_absorb_s : smac := fun sc =>
  let '(c, Z) := sc in
  match mklmvS c with
  | Some v => match absR lin3s5_absorb.fuA lin3s5_absorb.fuL v with Some (c', k) => Some ((c', Z), k) | None => None end
  | None => None
  end.
Theorem try_absorb_s_sound : SMSound try_absorb_s.
Proof.
  intros [c Z] [c' Z'] k. cbn [try_absorb_s].
  destruct (mklmvS c) as [v|] eqn:E; [|discriminate].
  destruct (absR _ _ v) as [[c1 k1]|] eqn:Ea; [|discriminate].
  intro H. injection H as <- <- <-.
  destruct (mklmvS_spec _ _ E) as [_ HX].
  pose proof (absR_local _ _ v (appR c (matI Z)) c1 k1 (matI Z) Ea) as H1.
  rewrite try_absorb8F_w_eq, (try_absorb8F_v_eq _ _ _ _ (HX (matI Z))) in H1.
  exact (lin3s8_absorb.try_absorb8F_sound _ _ _ _ _ H1).
Qed.

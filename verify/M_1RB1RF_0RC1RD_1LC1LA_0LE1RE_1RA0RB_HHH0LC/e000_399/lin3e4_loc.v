From BusyCoq Require BB62.
From L3 Require lin3e1b_sim9 lin3m2_rcfg lin3m3_beven lin3m3_chain lin3m3_ovf lin3m3_reent lin3r4_loc lin3r4_win lin3s2_ax lin3s2_frame lin3s2_level0 lin3s2_train lin3s3_ret lin3s3_walk lin3s4_aend lin3s4_ident lin3s4_iter lin3s4_ret2 lin3s4_sweep3 lin3s5_child lin3s6_guard lin3s6_kd lin3s9_child lin3s9_flev lin3s9_tok.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s4_sim lin3s10_core lin3s10_lm lin3s11_tape lin3s11_frame lin3s12_aend lin3s12_sweep lin3s13_konst lin3s13_reent lin3s13_fdacc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition WLoc (f : mac) : Prop :=
  forall c c' k, f c = Some (c', k) -> forall X, LB (denote (appR c X)) (denote (appR c' X)) k.
Definition orM (f g : mac) : mac := fun c => match f c with Some r => Some r | None => g c end.
Lemma orM_wloc f g : WLoc f -> WLoc g -> WLoc (orM f g).
Proof.
  intros Hf Hg c c' k. unfold orM. destruct (f c) as [[c1 k1]|] eqn:E.
  - intro H. injection H as <- <-. exact (Hf _ _ _ E).
  - exact (Hg c c' k).
Qed.
Definition ifM (b : rcfg -> bool) (f : mac) : mac := fun c => if b c then f c else None.
Lemma ifM_wloc b f : WLoc f -> WLoc (ifM b f).
Proof. intros Hf c c' k. unfold ifM. destruct (b c); [apply Hf|discriminate]. Qed.
Lemma denote_R q LL s R1 R2 : den R1 0inf = den R2 0inf -> denote (q, LL, s, R1) = denote (q, LL, s, R2).
Proof. intro H. rewrite !denote_eq, H. reflexivity. Qed.
Theorem wloc_of (f m : mac) : MSound m ->
  (forall c c' k X, f c = Some (c', k) -> exists c'', m (appR c X) = Some (c'', k) /\ denote c'' = denote (appR c' X)) ->
  WLoc f.
Proof.
  intros Hm Hl c c' k H X. destruct (Hl c c' k X H) as (c'' & E1 & E2).
  rewrite <- E2. exact (Hm _ _ _ E1).
Qed.
Definition gV (gv : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : mac := fun c =>
  match mklmvS c with Some v => if guard v then gv v c else None | None => None end.
Definition LocalVD (gv : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : Prop :=
  forall v c c2 c' k X, guard v = true -> gv v c = Some (c', k) ->
    exists c'', gv (vapp v X) c2 = Some (c'', k) /\ denote c'' = denote (appR c' X).
Lemma LocalV_D gv guard : LocalV gv guard -> LocalVD gv guard.
Proof. intros H v c c2 c' k X Hg E. exists (appR c' X). split; [exact (H v c c2 c' k X Hg E)|reflexivity]. Qed.
Theorem gV_wloc gv guard (m : mac) : MSound m -> (forall c v, mklmv c = Some v -> gv v c = m c) ->
  LocalVD gv guard -> WLoc (gV gv guard).
Proof.
  intros Hm Heq Hl c c' k H X. unfold gV in H.
  destruct (mklmvS c) as [v|] eqn:E; [|discriminate].
  destruct (guard v) eqn:Eg; [|discriminate].
  destruct (mklmvS_spec _ _ E) as [_ HX].
  destruct (Hl v c (appR c X) c' k X Eg H) as (c'' & E1 & E2).
  rewrite (Heq _ _ (HX X)) in E1. rewrite <- E2. exact (Hm _ _ _ E1).
Qed.
Definition len1 (R : list run) : bool := match R with _ :: _ => true | [] => false end.
Lemma len1_ne R : len1 R = true -> R <> [].
Proof. destruct R; cbn; congruence. Qed.
Lemma pushn_app' b n R X : len1 R = true -> pushn b n (R ++ X) = pushn b n R ++ X.
Proof. intro H. apply pushn_app, len1_ne, H. Qed.
Lemma len2_len1 R : len2 R = true -> len1 R = true.
Proof. destruct R as [|? [|]]; cbn; congruence. Qed.
Lemma app_cons_assoc (a : run) A B : (a :: A) ++ B = a :: (A ++ B).
Proof. reflexivity. Qed.
Ltac vsimpl := cbn [vapp vn vL0 vDg vT vR vX vdec vphi vP vmem] in *.
Definition reentG (v : lmv) : bool :=
  match vR v with _ :: _ :: _ :: _ :: _ :: _ :: _ => true | _ => false end.
Lemma reent_local : LocalVD try_reent_v13 reentG.
Proof.
  apply LocalV_D. intros v c c2 c' k X Hg H. unfold reentG in Hg. unfold try_reent_v13 in H |- *. vsimpl.
  destruct (vn v =? 2)%N; [|discriminate]. destruct (vmem v && tail_eqb (vT v) t1)%bool; [|discriminate].
  destruct (vR v) as [|[[] G] [|[[] a] [|[[] H0] [|[[] b] [|[[] H1] [|r Rt]]]]]]; try discriminate.
  cbn [app]. destruct (N.eqb a 6 && N.eqb b 6)%bool; [|discriminate].
  destruct (reentChk13 _ G H0 H1) as [[e st]|]; [|discriminate].
  injection H as <- <-. rewrite lm_out_app, <- (pushn_app _ _ (r :: Rt) X) by congruence. reflexivity.
Qed.
Theorem reent_wloc : WLoc (gV try_reent_v13 reentG).
Proof.
  apply (gV_wloc _ _ lin3m3_reent.try_reent).
  - exact lin3m3_reent.try_reent_sound.
  - intros c v Hv. rewrite try_reent_v13_eq. exact (try_reent_v_eq c v Hv).
  - exact reent_local.
Qed.
Definition childG (v : lmv) : bool :=
  match vdec v with
  | Some (FE Pb _, _) =>
    match vR v with
    | (S0, _) :: R1 => match strip (rle_cells (WOvC Pb)) R1 with Some ((S0, _) :: Rt) => len1 Rt | _ => false end
    | _ => false
    end
  | _ => false
  end.
Lemma child_local fs fu fc : LocalVD (try_child10F_v fs fu fc) childG.
Proof.
  apply LocalV_D. intros v c c2 c' k X Hg H. unfold childG in Hg. unfold try_child10F_v in H |- *. vsimpl.
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try discriminate.
  destruct (_ && _ && _ && _)%bool; [|discriminate].
  destruct (vR v) as [|[[] gbc] R1]; try discriminate. cbn [app].
  destruct (strip (rle_cells (WOvC Pb)) R1) as [[|[[] Gr] Rt]|] eqn:ES; try discriminate.
  rewrite (strip_app _ _ _ X ES). cbn [app].
  destruct (lin3s9_child.childRun9 _ _ _ _ _ _) as [[[[[P' s'] uf] inc] cE]|]; [|discriminate].
  destruct (_ && _)%bool; [|discriminate].
  injection H as <- <-. rewrite lm_out_app, pushn_app' by exact Hg. reflexivity.
Qed.
Theorem child_wloc : WLoc (gV (try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) childG).
Proof.
  apply (gV_wloc _ _ lin3s9_child.try_child10).
  - exact lin3s9_child.try_child10_sound.
  - intros c v Hv. rewrite (try_child10F_v_eq _ _ _ c v Hv). reflexivity.
  - apply child_local.
Qed.
Definition bcovfG (v : lmv) : bool :=
  match vR v with (S0, _) :: Rt => len1 Rt | _ => false end.
Lemma bcovf_local : LocalVD try_bcovf_v bcovfG.
Proof.
  apply LocalV_D. intros v c c2 c' k X Hg H. unfold bcovfG in Hg. unfold try_bcovf_v in H |- *. vsimpl.
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try discriminate.
  destruct (_ && _ && _ && _)%bool; [|discriminate].
  destruct (vR v) as [|[[] G0] Rt]; try discriminate. cbn [app lin3m3_ovf.blankfix] in H |- *.
  destruct (usedOvC Pb rho <=? G0)%N; [|discriminate].
  injection H as <- <-. cbn [appR]. rewrite app_cons_assoc, <- app_assoc, pushn_app' by exact Hg. reflexivity.
Qed.
Theorem bcovf_wloc : WLoc (gV try_bcovf_v bcovfG).
Proof.
  apply (gV_wloc _ _ lin3m3_ovf.try_bcovf).
  - exact lin3m3_ovf.try_bcovf_sound.
  - exact (fun c v Hv => try_bcovf_v_eq c v Hv).
  - exact bcovf_local.
Qed.
Lemma deathRunsL_app m Ms g Rt X : len1 Rt = true ->
  lin3m3_beven.deathRunsL m Ms g Rt ++ X = lin3m3_beven.deathRunsL m Ms g (Rt ++ X).
Proof.
  intro H. unfold lin3m3_beven.deathRunsL. cbn [app]. rewrite <- app_assoc. cbn [app].
  rewrite pushn_app' by exact H. reflexivity.
Qed.
Definition bevenG (v : lmv) : bool :=
  match vR v with _ :: _ :: _ :: Rt => len1 Rt | _ => false end.
Lemma beven_local : LocalVD try_beven_v13 bevenG.
Proof.
  apply LocalV_D. intros v c c2 c' k X Hg H. unfold bevenG in Hg. unfold try_beven_v13 in H |- *. vsimpl.
  destruct (vmem v && tail_eqb (vT v) t1)%bool; [|discriminate].
  destruct (vR v) as [|[[] G] [|[[] m6] [|[[] H'] Rt]]]; try discriminate. cbn [app].
  destruct (N.eqb m6 6); [|discriminate].
  destruct (bevenChk13 _ G H') as [[e' st]|]; [|discriminate].
  injection H as <- <-. cbn [appR]. rewrite deathRunsL_app by exact Hg. reflexivity.
Qed.
Theorem beven_wloc : WLoc (gV try_beven_v13 bevenG).
Proof.
  apply (gV_wloc _ _ lin3m3_beven.try_beven).
  - exact lin3m3_beven.try_beven_sound.
  - intros c v Hv. rewrite try_beven_v13_eq. exact (try_beven_v_eq c v Hv).
  - exact beven_local.
Qed.
Lemma deathRuns_app y KdP n P Rt X : len1 Rt = true ->
  lin3m2_rcfg.deathRuns y KdP n P Rt ++ X = lin3m2_rcfg.deathRuns y KdP n P (Rt ++ X).
Proof.
  intro H. unfold lin3m2_rcfg.deathRuns. cbn [app]. rewrite <- app_assoc. cbn [app].
  rewrite pushn_app' by exact H. reflexivity.
Qed.
Definition deathG (v : lmv) : bool := match vR v with (S0, _) :: Rt => len1 Rt | _ => false end.
Lemma death_local : LocalVD try_death3_v deathG.
Proof.
  apply LocalV_D. intros v c c2 c' k X Hg H. unfold deathG in Hg.
  unfold try_death3_v, death_quick_v, try_deathK_v in H |- *. vsimpl.
  destruct (vR v) as [|[[] G] Rt]; try discriminate. cbn [app].
  destruct (negb _); [discriminate|].
  destruct (vmem v && tail_eqb (vT v) t1)%bool; [|discriminate].
  destruct (Z.leb _ _); [|discriminate].
  injection H as <- <-. cbn [appR]. rewrite deathRuns_app by exact Hg. reflexivity.
Qed.
Theorem death_wloc : WLoc (gV try_death3_v deathG).
Proof.
  apply (gV_wloc _ _ lin3s6_kd.try_death3).
  - exact lin3s6_kd.try_death3_sound.
  - exact (fun c v Hv => try_death3_v_eq c v Hv).
  - exact death_local.
Qed.
Lemma hcm_app k : forall R R' X, lin3s4_aend.hcm k R = Some R' ->
  lin3m2_rcfg.nmk R = S k /\ lin3m2_rcfg.nmk (R ++ X) = S k /\ lin3s4_aend.hcm k (R ++ X) = Some (R' ++ X).
Proof.
  induction k as [|k IH]; intros R R' X H;
    destruct R as [|[[] m] [|[[] g] R'']]; cbn [lin3s4_aend.hcm] in H; try discriminate;
    destruct (N.eqb m 6 && N.eqb g _)%bool eqn:E; try discriminate;
    cbn [app lin3s4_aend.hcm]; rewrite E;
    (assert (Hm : m = 6%N) by (apply andb_prop in E as [E1 _]; apply N.eqb_eq; exact E1)); subst m;
    cbn [lin3m2_rcfg.nmk]; rewrite N.eqb_refl.
  - rewrite (strip_app _ _ _ X H). apply strip_spec in H. subst R''. unfold lin3m2_rcfg.ddRuns. cbn. auto.
  - destruct (IH _ _ X H) as (E1 & E2 & E3). rewrite E1, E2, E3. auto.
Qed.
Definition aendG (v : lmv) : bool :=
  match vR v with
  | (S0, _) :: Rt =>
    match lin3s4_aend.hcm (lin3m2_rcfg.nmk Rt - 1) Rt with Some ((S0, _) :: Rr) => len1 Rr | _ => false end
  | _ => false
  end.
Lemma aend_local : LocalVD try_aend4_vF13 aendG.
Proof.
  apply LocalV_D. intros v c c2 c' k X Hg H. unfold aendG in Hg. unfold try_aend4_vF13 in H |- *. vsimpl.
  destruct (N.eqb (vn v) 2); [|discriminate]. destruct (vmem v && tail_eqb (vT v) t1)%bool; [|discriminate].
  destruct (vR v) as [|[[] G] Rt]; try discriminate. cbn [app].
  destruct (lin3s4_aend.hcm (lin3m2_rcfg.nmk Rt - 1) Rt) as [[|[[] Gd] Rr]|] eqn:Eh; try discriminate.
  destruct (hcm_app _ _ _ X Eh) as (E1 & E2 & E3).
  rewrite E2, <- E1, E3. cbn [app].
  destruct (aendChkG _ _ _ _) as [[[wb x] u]|]; [|discriminate].
  destruct (_ <=? Gd)%N; [|discriminate].
  injection H as <- <-. rewrite lm_out_app, pushn_app' by exact Hg. reflexivity.
Qed.
Theorem aend_wloc : WLoc (gV try_aend4_vF13 aendG).
Proof.
  apply (gV_wloc _ _ lin3s4_aend.try_aend4).
  - exact lin3s4_aend.try_aend4_sound.
  - intros c v Hv. rewrite try_aend4_vF13_eq, try_aend4_vF_eq. exact (try_aend4_v_eq c v Hv).
  - exact aend_local.
Qed.
Lemma twalk_app T U Cc W n : forall R e acc e' acc' R' X, (length R <= n)%nat ->
  lin3s2_train.twalk T U Cc W e R acc = (e', acc', R') -> len2 R' = true ->
  lin3s2_train.twalk T U Cc W e (R ++ X) acc = (e', acc', R' ++ X).
Proof.
  induction n as [|n IH]; intros R e acc e' acc' R' X Hl H H2.
  - destruct R; [|cbn in Hl; lia]. cbn in H. injection H as _ _ <-. discriminate.
  - destruct R as [|[[] k] R1].
    + cbn in H. injection H as _ _ <-. discriminate.
    + cbn [lin3s2_train.twalk app] in H |- *. injection H as <- <- <-. reflexivity.
    + destruct R1 as [|[[] Hh] R2].
      * cbn in H. injection H as _ _ <-. discriminate.
      * cbn [app]. cbn [lin3s2_train.twalk] in H |- *.
        destruct (lin3s2_train.twOK T U Cc W k e Hh).
        -- apply IH; [cbn in Hl; lia | exact H | exact H2].
        -- injection H as <- <- <-. reflexivity.
      * cbn [lin3s2_train.twalk app] in H |- *. injection H as <- <- <-. reflexivity.
Qed.
Definition trainG (v : lmv) : bool :=
  match vR v with
  | (S0, G) :: Rt =>
    let '(T', U, Cc, W) := konst13 (vP v) in
    let '(e', acc, R') := lin3s2_train.twalk T' U Cc W (Z.of_N G - U) Rt [] in len2 R'
  | _ => false
  end.
Lemma train_local : LocalVD try_train_v13 trainG.
Proof.
  apply LocalV_D. intros v c c2 c' k X Hg H. unfold trainG in Hg. unfold try_train_v13 in H |- *. vsimpl.
  destruct (N.eqb (vn v) 2); [|discriminate]. destruct (vmem v && tail_eqb (vT v) t1)%bool; [|discriminate].
  destruct (vR v) as [|[[] G] Rt]; try discriminate. cbn [app].
  destruct (konst13 (vP v)) as [[[T' U] Cc] W].
  destruct (lin3s2_train.twalk T' U Cc W (Z.of_N G - U) Rt []) as [[e' acc] R'] eqn:Ew.
  rewrite (twalk_app _ _ _ _ (length Rt) _ _ _ _ _ _ X (le_n _) Ew Hg).
  destruct acc as [|a acc]; [discriminate|].
  injection H as <- <-. rewrite lm_out_app, pushn_app' by (apply len2_len1, Hg).
  reflexivity.
Qed.
Theorem train_wloc : WLoc (gV try_train_v13 trainG).
Proof.
  apply (gV_wloc _ _ lin3s2_train.try_train).
  - exact lin3s2_train.try_train_sound.
  - intros c v Hv. rewrite try_train_v13_eq. exact (try_train_v_eq c v Hv).
  - exact train_local.
Qed.
Definition fdescG (v : lmv) : bool := match vR v with (S0, _) :: Rt => len1 Rt | _ => false end.
Lemma fdesc_local : LocalVD try_fdesc12_vA fdescG.
Proof.
  apply LocalV_D. intros v c c2 c' k X Hg H. unfold fdescG in Hg. unfold try_fdesc12_vA, fdesc_out12_vA in H |- *.
  vsimpl. destruct (_ || _)%bool; [|discriminate].
  destruct (vR v) as [|[[] G] Rt]; try discriminate. cbn [app].
  destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try discriminate.
  destruct (_ && _)%bool; [|discriminate].
  destruct (fdescA _ _ _ _ _ _ _ _) as [[[[q' s'] n'] A'] acc'].
  destruct (Nat.ltb q' q); [|discriminate].
  injection H as <- <-. rewrite lm_out_app, pushn_app' by exact Hg. reflexivity.
Qed.
Lemma try_fdesc12_sound : MSound lin3s9_flev.try_fdesc12.
Proof. intros c c' k. rewrite lin3s9_flev.try_fdesc12_eq. apply lin3s9_tok.try_fdesc10_sound. Qed.
Theorem fdesc_wloc : WLoc (gV try_fdesc12_vA fdescG).
Proof.
  apply (gV_wloc _ _ lin3s9_flev.try_fdesc12).
  - exact try_fdesc12_sound.
  - intros c v Hv. rewrite try_fdesc12_vA_eq. exact (try_fdesc12_v_eq c v Hv).
  - exact fdesc_local.
Qed.
Theorem iter_wloc : WLoc (gV try_iterV_v iterG).
Proof.
  apply (gV_wloc _ _ lin3s6_guard.try_iterV).
  - exact lin3s6_guard.try_iterV_sound.
  - exact (fun c v Hv => try_iterV_v_eq c v Hv).
  - apply LocalV_D, iterV_local.
Qed.
Lemma avail_app R X : len2 R = true -> avail (R ++ X) = avail R.
Proof. destruct R as [|[[] g] [|r R]]; cbn; congruence. Qed.
Lemma pushn_ne b n R : R <> [] -> pushn b n R <> [].
Proof.
  intro H. destruct n as [|p]; [exact H|]. destruct R as [|[b' k] R]; [congruence|]. cbn [pushn].
  destruct (sym_eqb b b'); discriminate.
Qed.
Lemma rest_take_app R u R2 X : len2 R = true -> rest_take R u = Some R2 ->
  rest_take (R ++ X) u = Some (R2 ++ X) /\ len1 R2 = true.
Proof.
  intros H2 H. destruct R as [|[[] g] [|r R]]; try discriminate; cbn [rest_take app] in H |- *.
  - destruct (u <=? g)%N; [|discriminate]. injection H as <-.
    rewrite <- (pushn_app _ _ (r :: R) X) by congruence. split; [reflexivity|].
    destruct (pushn S0 (g - u) (r :: R)) eqn:E; [|reflexivity]. exfalso. exact (pushn_ne S0 (g - u) (r :: R) ltac:(discriminate) E).
  - destruct (u =? 0)%N; [|discriminate]. injection H as <-. split; reflexivity.
Qed.
Lemma choose8C_app Fm s cs R X : len2 R = true -> choose8C Fm s cs (R ++ X) = choose8C Fm s cs R.
Proof. intro H. unfold choose8C. rewrite avail_app by exact H. reflexivity. Qed.
Definition jumpM (c : rcfg) : option (rcfg * N) := match mklmv c with Some v => try_jump9_v v | None => None end.
Lemma jumpM_sound : MSound jumpM.
Proof.
  intros c c' k H. unfold jumpM in H. destruct (mklmv c) as [v|] eqn:Ev; [|discriminate].
  destruct (mklmv_den _ _ Ev) as [E _]. rewrite E.
  destruct (mklmv_inv _ _ Ev) as (LL & RR & n & L0 & Dg & T & R' & _ & _ & _ & _ & ->).
  rewrite (try_jump9_v_eq n L0 Dg T R' (enc Dg)) in H. exact (lin3e1b_sim9.try_jump9_sound _ _ _ _ _ _ _ H).
Qed.
Definition jumpG (v : lmv) : bool := len2 (vR v).
Lemma jump_local : LocalVD (fun v _ => try_jump9_v v) jumpG.
Proof.
  apply LocalV_D. intros v c c2 c' k X Hg H. unfold jumpG in Hg. unfold try_jump9_v, room_ok in H |- *. vsimpl.
  rewrite avail_app by exact Hg.
  destruct (avail (vR v)) as [g|] eqn:Ea; [destruct (24 <=? g)%N; [|discriminate]|];
  (destruct (vdec v) as [[Fm s]|]; [|discriminate];
   destruct (0 <? s)%N; [|discriminate]; destruct (famOKb Fm); [|discriminate];
   destruct (s <=? _)%N; [|discriminate];
   destruct (list_nat_eqb _ _); [|discriminate]; destruct (tail_eqb _ _); [|discriminate];
   rewrite choose8C_app by exact Hg;
   destruct (choose8C _ _ _ (vR v)) as [[[kk PSk] u]|]; [|discriminate];
   destruct (kk <=? s)%N; [|discriminate];
   destruct (rest_take (vR v) u) as [R2|] eqn:Er; [|discriminate];
   destruct (rest_take_app _ _ _ X Hg Er) as [Er' _]; rewrite Er';
   injection H as <- <-; rewrite lm_out_app; reflexivity).
Qed.
Theorem jump_wloc : WLoc (gV (fun v _ => try_jump9_v v) jumpG).
Proof.
  apply (gV_wloc _ _ jumpM).
  - exact jumpM_sound.
  - intros c v Hv. unfold jumpM. rewrite Hv. reflexivity.
  - exact jump_local.
Qed.
Lemma wordW_app R : forall cnt W R'' X, lin3r4_win.wordW cnt R = Some W -> strip W R = Some R'' -> len1 R'' = true ->
  lin3r4_win.wordW cnt (R ++ X) = Some W.
Proof.
  induction R as [|[b z] R IH]; intros cnt W R'' X H HS HL.
  - destruct cnt; cbn in H; injection H as <-; cbn in HS; injection HS as <-; discriminate.
  - destruct cnt as [|c0]; destruct b; cbn [lin3r4_win.wordW app] in H |- *;
      try (destruct (lin3r4_win.WROOM <=? z)%N; [exact H|discriminate]); try discriminate;
      [destruct (lin3r4_win.WROOM <=? z)%N; [exact H|]|];
      (destruct (lin3r4_win.wordW c0 R) as [W'|] eqn:E; [|discriminate]; cbn in H; injection H as <-;
       cbn [strip sym_eqb andb] in HS; rewrite N.eqb_refl in HS; rewrite (IH c0 W' R'' X E HS HL); reflexivity).
Qed.
Definition winG (v : lmv) : bool :=
  match lin3r4_win.wordW lin3r4_win.WRUNS (vR v) with
  | Some W => match strip W (vR v) with Some ((S0, _) :: R3) => len1 R3 | _ => false end
  | None => false
  end.
Local Opaque L3.lin3r4_win.wtry L3.lin3r4_win.wordW L3.lin3r4_win.wguard.
Lemma win_local : LocalVD try_win_v winG.
Proof.
  apply LocalV_D. intros v c c2 c' k X Hg H. unfold winG in Hg. unfold try_win_v in H |- *. vsimpl.
  destruct (vDg v) as [|d Ds]; [discriminate|]. destruct d as [|[|[|d]]]; try discriminate.
  destruct (lin3r4_win.wordW lin3r4_win.WRUNS (vR v)) as [W|] eqn:Ew; [|discriminate].
  destruct (strip W (vR v)) as [[|[[] z] R3]|] eqn:Es; try discriminate.
  rewrite (wordW_app _ _ _ _ X Ew Es eq_refl), (strip_app _ _ _ X Es).
  destruct (lin3r4_win.wguard W _ _); [|discriminate].
  destruct (lin3r4_win.wtry _ _ _ _ _) as [[[U x] [[[[K Ld'] T'] z'] kk]]|]; [|discriminate].
  match type of H with context [rest_take ?a ?b] =>
    destruct (rest_take a b) as [R4|] eqn:Er; [|discriminate];
    assert (H2 : len2 a = true) by (destruct R3; [discriminate|reflexivity]) end.
  destruct (rest_take_app _ _ _ X H2 Er) as [Er' HR4]. rewrite Er'.
  injection H as <- <-. rewrite lm_out_app, pushn_app' by exact HR4. reflexivity.
Qed.
Local Transparent L3.lin3r4_win.wtry L3.lin3r4_win.wordW L3.lin3r4_win.wguard.
Theorem win_wloc : WLoc (gV try_win_v winG).
Proof.
  apply (gV_wloc _ _ lin3r4_win.try_win).
  - exact lin3r4_win.try_win_sound.
  - exact (fun c v Hv => try_win_v_eq c v Hv).
  - exact win_local.
Qed.
Lemma wtakeC_app n : forall R acc w h R' X, lin3s4_ident.wtakeC n R acc = Some (w, h, R') ->
  lin3s4_ident.wtakeC n (R ++ X) acc = Some (w, h, R' ++ X).
Proof.
  induction n as [|n IH]; intros R acc w h R' X H; [discriminate|].
  destruct R as [|[[] h0] R]; cbn [lin3s4_ident.wtakeC app] in H |- *; [discriminate| |].
  - destruct (8 <? h0)%N; [injection H as <- <- <-; reflexivity|].
    destruct (h0 =? 0)%N; [discriminate|]. exact (IH _ _ _ _ _ X H).
  - destruct (64 <? h0)%N; [discriminate|]. destruct (h0 =? 0)%N; [discriminate|]. exact (IH _ _ _ _ _ X H).
Qed.
Definition identG (c : rcfg) : bool :=
  let '(_, _, _, RR) := c in
  match parse7R RR with
  | Some (Dg, T, _ :: _ :: _) =>
    match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
    | Some Rt => match lin3s4_ident.wtakeC 64 Rt [] with Some (_, _, R') => len1 R' | None => false end
    | None => false
    end
  | _ => false
  end.
Theorem ident_wloc : WLoc (ifM identG lin3s4_ident.try_ident).
Proof.
  apply (wloc_of _ lin3s4_ident.try_ident lin3s4_ident.try_ident_sound).
  intros c c' k X H. unfold ifM in H. destruct (identG c) eqn:Hg; [|discriminate].
  exists (appR c' X). split; [|reflexivity].
  destruct c as [[[q LL] s] RR]. unfold identG in Hg.
  destruct q, s; cbn [lin3s4_ident.try_ident] in H; try discriminate. cbn [appR lin3s4_ident.try_ident].
  destruct (left_split LL) as [[n L0]|]; [|discriminate].
  rewrite parse7_R in H |- *.
  destruct (parse7R RR) as [[[Dg T] R2]|] eqn:Ep; [|discriminate].
  destruct R2 as [|r1 [|r2 R2]]; try discriminate.
  rewrite (parse7R_app _ _ _ _ X Ep) by (cbn; lia).
  destruct (strip _ RR) as [Rt|] eqn:Es; [|discriminate]. rewrite (strip_app _ _ _ X Es).
  destruct (lin3s4_ident.wtakeC 64 Rt []) as [[[w h] R']|] eqn:Ew; [|discriminate].
  rewrite (wtakeC_app _ _ _ _ _ _ X Ew).
  destruct w as [|w0 w]; [discriminate|].
  destruct (lin3m3_chain.tokz _ _ _) as [[Y T']|]; [|discriminate].
  destruct (lin3m3_chain.sym_list_eqb _ _); [|discriminate].
  destruct (lin3s4_iter.itl _ _ _ _ _ _) as [[[Zz T''] kk] u].
  destruct (Nat.leb 1 kk); [|discriminate].
  injection H as <- <-. rewrite lm_out_app, pushn_app' by exact Hg. reflexivity.
Qed.
Lemma swp3S_none R X : swp3S R = None -> len2 R = true -> swp3S (R ++ X) = None.
Proof.
  intros H H2. destruct R as [|[[] a] [|[[] g] R']]; try discriminate; cbn [swp3S app] in H |- *; try reflexivity.
  destruct (N.ltb 0 a && N.eqb (N.modulo a 3) 0)%bool; [|reflexivity].
  destruct (N.eqb g 1).
  - destruct R' as [|[[] a1] R2]; try discriminate. destruct (swp3S _) as [[[? ?] ?]|]; discriminate.
  - destruct (N.ltb 1 g); [discriminate|reflexivity].
Qed.
Lemma swp3S_app n : forall R ms g R' X, (length R <= n)%nat -> swp3S R = Some (ms, g, R') -> len2 R' = true ->
  swp3S (R ++ X) = Some (ms, g, R' ++ X).
Proof.
  induction n as [|n IH]; intros R ms g R' X Hl H H2.
  - destruct R; [discriminate|cbn [length] in Hl; lia].
  - destruct R as [|[[] a] [|[[] g0] R1]]; try discriminate. cbn [swp3S app] in H |- *.
    destruct (N.ltb 0 a && N.eqb (N.modulo a 3) 0)%bool; [|discriminate].
    destruct (N.eqb g0 1).
    + destruct R1 as [|[[] a1] R2]; cbn [app] in H |- *.
      * injection H as _ _ <-. discriminate.
      * injection H as <- <- <-. reflexivity.
      * match type of H with context [swp3S ?a] => destruct (swp3S a) as [[[ms2 g2] R2']|] eqn:E2 end.
        -- injection H as <- <- <-. rewrite <- app_cons_assoc.
           match type of E2 with swp3S ?a = _ => assert (HL : (length a <= n)%nat) by (cbn [length] in *; lia) end.
           rewrite (IH _ _ _ _ X HL E2 H2). reflexivity.
        -- injection H as <- <- <-. rewrite <- app_cons_assoc, (swp3S_none _ X E2 H2). reflexivity.
    + destruct (N.ltb 1 g0); [|discriminate]. injection H as <- <- <-. reflexivity.
Qed.
Definition sweepG (c : rcfg) : bool :=
  let '(_, _, _, RR) := c in match swp3S RR with Some (_, _, R') => len2 R' | None => false end.
Lemma try_sweep3F_sound : MSound try_sweep3F.
Proof. intros c c' k. rewrite try_sweep3F_eq. apply lin3s4_sweep3.try_sweep3_sound. Qed.
Theorem sweep_wloc : WLoc (ifM sweepG try_sweep3F).
Proof.
  apply (wloc_of _ try_sweep3F try_sweep3F_sound).
  intros c c' k X H. unfold ifM in H. destruct (sweepG c) eqn:Hg; [|discriminate].
  exists (appR c' X). split; [|reflexivity].
  destruct c as [[[q LL] s] RR]. unfold sweepG in Hg.
  destruct q, s; cbn [try_sweep3F] in H; try discriminate. cbn [appR try_sweep3F].
  destruct (swp3S RR) as [[[ms g] R']|] eqn:Es; [|discriminate].
  rewrite (swp3S_app _ _ _ _ _ X (le_n _) Es Hg).
  injection H as <- <-. cbn [appR]. rewrite pushn_app' by (apply len2_len1, Hg). reflexivity.
Qed.
Definition locCore (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  let '(lw, Lr) := lin3r4_loc.takeW lin3r4_loc.NRW LL in
  let '(rw, Rr) := lin3r4_loc.takeW lin3r4_loc.NRW RR in
  match lin3r4_loc.lsearch lin3r4_loc.LFUEL (q, lw, s, rw) 0 None with
  | Some (S n) =>
    match lin3r4_loc.wsteps (S n) (q, lw, s, rw) with
    | Some (q', lw', s', rw') => Some ((q', lin3r4_loc.pushL lw' Lr, s', lin3r4_loc.pushL rw' Rr), N.of_nat (S n))
    | None => None
    end
  | _ => None
  end.
Lemma locCore_sound : MSound locCore.
Proof.
  intros c c' k H. destruct c as [[[q LL] s] RR]. unfold locCore in H.
  destruct (lin3r4_loc.takeW lin3r4_loc.NRW LL) as [lw Lr] eqn:EL.
  destruct (lin3r4_loc.takeW lin3r4_loc.NRW RR) as [rw Rr] eqn:ER.
  destruct (lin3r4_loc.lsearch lin3r4_loc.LFUEL (q, lw, s, rw) 0 None) as [[|n]|]; try discriminate.
  destruct (lin3r4_loc.wsteps (S n) (q, lw, s, rw)) as [[[[q' lw'] s'] rw']|] eqn:Ew; [|discriminate].
  injection H as <- <-.
  pose proof (lin3r4_loc.wsteps_sound (den Lr 0inf) (den Rr 0inf) _ _ _ Ew) as Hm.
  exists (S n). split; [lia|].
  rewrite !denote_eq, !lin3r4_loc.pushL_den, (lin3r4_loc.takeW_den _ _ _ _ EL), (lin3r4_loc.takeW_den _ _ _ _ ER).
  exact Hm.
Qed.
Lemma takeW_app nr : forall LL cs rest X, lin3r4_loc.takeW nr LL = (cs, rest) -> len1 rest = true ->
  lin3r4_loc.takeW nr (LL ++ X) = (cs, rest ++ X).
Proof.
  induction nr as [|nr IH]; intros LL cs rest X H HL.
  - destruct LL as [|[b n] L']; cbn [lin3r4_loc.takeW] in H; [injection H as _ <-; discriminate|].
    cbn [lin3r4_loc.takeW app]. destruct (3 <=? n)%N; injection H as <- <-; reflexivity.
  - destruct LL as [|[b n] L']; cbn [lin3r4_loc.takeW] in H; [injection H as _ <-; discriminate|].
    cbn [lin3r4_loc.takeW app]. destruct (n <=? lin3r4_loc.BW)%N.
    + destruct (lin3r4_loc.takeW nr L') as [cs' rest'] eqn:E. injection H as <- <-.
      rewrite (IH _ _ _ X E HL). reflexivity.
    + destruct (3 <=? n)%N; injection H as <- <-; reflexivity.
Qed.
Lemma pushL_app cs L X : len1 L = true -> lin3r4_loc.pushL cs (L ++ X) = lin3r4_loc.pushL cs L ++ X.
Proof.
  intro H. unfold lin3r4_loc.pushL. induction cs as [|b cs IH]; [reflexivity|]. cbn [fold_right].
  rewrite IH. apply pushn_app. clear IH. induction cs as [|b' cs IH]; cbn [fold_right].
  - apply len1_ne, H.
  - apply pushn_ne, IH.
Qed.
Definition locG (c : rcfg) : bool :=
  let '(_, _, _, RR) := c in let '(_, Rr) := lin3r4_loc.takeW lin3r4_loc.NRW RR in len1 Rr.
Theorem loc_wloc : WLoc (ifM locG locCore).
Proof.
  apply (wloc_of _ locCore locCore_sound).
  intros c c' k X H. unfold ifM in H. destruct (locG c) eqn:Hg; [|discriminate].
  exists (appR c' X). split; [|reflexivity].
  destruct c as [[[q LL] s] RR]. unfold locG in Hg. unfold locCore in H |- *. cbn [appR].
  destruct (lin3r4_loc.takeW lin3r4_loc.NRW LL) as [lw Lr].
  destruct (lin3r4_loc.takeW lin3r4_loc.NRW RR) as [rw Rr] eqn:ER.
  rewrite (takeW_app _ _ _ _ X ER Hg).
  destruct (lin3r4_loc.lsearch _ _ _ _) as [[|n]|]; try discriminate.
  destruct (lin3r4_loc.wsteps (S n) _) as [[[[q' lw'] s'] rw']|]; [|discriminate].
  injection H as <- <-. cbn [appR]. rewrite pushL_app by exact Hg. reflexivity.
Qed.
Lemma retV_cong Tk : forall V V' r r', den V r = den V' r' ->
  den (lin3s3_ret.retV Tk V) r = den (lin3s3_ret.retV Tk V') r'.
Proof.
  induction Tk as [|t Tk IH]; intros V V' r r' H; cbn [lin3s3_ret.retV]; [exact H|].
  apply IH. rewrite !lin3s2_level0.pushm_den, H. reflexivity.
Qed.
Lemma retV_app_den A Tk n Rr X :
  den (A ++ lin3s3_ret.retV Tk (lin3s2_level0.pushm S0 n (Rr ++ X))) 0inf =
  den ((A ++ lin3s3_ret.retV Tk (lin3s2_level0.pushm S0 n Rr)) ++ X) 0inf.
Proof.
  rewrite <- app_assoc, !den_app. f_equal. apply retV_cong. rewrite !lin3s2_level0.pushm_den, den_app. reflexivity.
Qed.
Theorem ret2_wloc : WLoc lin3s4_ret2.try_ret2.
Proof.
  apply (wloc_of _ lin3s4_ret2.try_ret2 lin3s4_ret2.try_ret2_sound).
  intros c c' k X H. destruct c as [[[q LL] s] RR].
  destruct q, s; cbn [lin3s4_ret2.try_ret2] in H; try discriminate.
  destruct RR as [|[[] a] Rr]; try discriminate. cbn [appR app lin3s4_ret2.try_ret2].
  destruct (2 <=? a)%N; [|discriminate].
  destruct (lin3s3_ret.parseTop lin3s4_ret2.bigF LL) as [Tk|]; [|discriminate].
  injection H as <- <-. eexists. split; [reflexivity|]. cbn [appR]. apply denote_R. apply retV_app_den.
Qed.
Lemma walk_app_den Tk n Rr X :
  den (lin3s2_level0.pushm S0 2 (lin3s3_ret.retV Tk (lin3s2_level0.pushm S0 n (Rr ++ X)))) 0inf =
  den (lin3s2_level0.pushm S0 2 (lin3s3_ret.retV Tk (lin3s2_level0.pushm S0 n Rr)) ++ X) 0inf.
Proof.
  rewrite den_app, !lin3s2_level0.pushm_den. f_equal. apply retV_cong.
  rewrite !lin3s2_level0.pushm_den, den_app. reflexivity.
Qed.
Theorem walkN2_wloc : WLoc lin3s4_ret2.try_walkN2.
Proof.
  apply (wloc_of _ lin3s4_ret2.try_walkN2 lin3s4_ret2.try_walkN2_sound).
  intros c c' k X H. destruct c as [[[q LL] s] RR].
  destruct q, s; cbn [lin3s4_ret2.try_walkN2] in H; try discriminate.
  destruct RR as [|[[] a] Rr]; try discriminate. cbn [appR app lin3s4_ret2.try_walkN2].
  destruct (2 <=? a)%N; [|discriminate].
  destruct (lin3s3_walk.parseToks lin3s4_ret2.bigF LL) as [[|t Tk] Lr]; [discriminate|].
  injection H as <- <-. eexists. split; [reflexivity|]. cbn [appR]. apply denote_R. apply walk_app_den.
Qed.
Lemma try_L0B_sound : MSound lin3s2_level0.try_L0B.
Proof.
  intros c c' k H. apply lin3s2_level0.try_L0_sound. unfold lin3s2_level0.try_L0. rewrite H. reflexivity.
Qed.
Lemma try_L0A_sound : MSound lin3s2_level0.try_L0A.
Proof.
  intros c c' k. destruct c as [[[q LL] s] RR]. destruct q, s; cbn [lin3s2_level0.try_L0A]; try discriminate.
  destruct (lin3s2_level0.runs_eqb LL lin3s2_level0.LL0) eqn:EL; [|discriminate].
  apply lin3s2_level0.runs_eqb_eq in EL. subst LL.
  destruct (strip lin3s2_level0.preA RR) as [[|[[] g] Rr]|] eqn:E; try discriminate.
  destruct (N.leb_spec (lin3s2_level0.NWN + 4) g) as [Hg|]; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  apply strip_spec in E. subst RR. apply lin3s2_level0.LB_of_progress, lin3s2_level0.L0A_run, Hg.
Qed.
Lemma pushm_app_den A b n Rr X :
  den (A ++ lin3s2_level0.pushm b n (Rr ++ X)) 0inf = den ((A ++ lin3s2_level0.pushm b n Rr) ++ X) 0inf.
Proof. rewrite <- app_assoc, !den_app, !lin3s2_level0.pushm_den, den_app. reflexivity. Qed.
Ltac redM f := cbv beta iota zeta delta [appR f] in *.
Theorem L0B_wloc : WLoc lin3s2_level0.try_L0B.
Proof.
  apply (wloc_of _ _ try_L0B_sound). intros c c' k X H. destruct c as [[[q LL] s] RR].
  destruct q, s; redM lin3s2_level0.try_L0B; try discriminate.
  destruct (lin3s2_level0.runs_eqb LL lin3s2_level0.LL0); [|discriminate].
  destruct (strip lin3s2_level0.preB RR) as [[|[[] g] Rr]|] eqn:E; try discriminate.
  rewrite (strip_app _ _ _ X E). cbv beta iota delta [app]. destruct (_ <=? g)%N; [|discriminate].
  injection H as <- <-. eexists. split; [reflexivity|]. apply denote_R, pushm_app_den.
Qed.
Theorem L0A_wloc : WLoc lin3s2_level0.try_L0A.
Proof.
  apply (wloc_of _ _ try_L0A_sound). intros c c' k X H. destruct c as [[[q LL] s] RR].
  destruct q, s; redM lin3s2_level0.try_L0A; try discriminate.
  destruct (lin3s2_level0.runs_eqb LL lin3s2_level0.LL0); [|discriminate].
  destruct (strip lin3s2_level0.preA RR) as [[|[[] g] Rr]|] eqn:E; try discriminate.
  rewrite (strip_app _ _ _ X E). cbv beta iota delta [app]. destruct (_ <=? g)%N; [|discriminate].
  injection H as <- <-. eexists. split; [reflexivity|]. apply denote_R. unfold lin3s2_level0.outAO.
  rewrite !app_assoc. apply pushm_app_den.
Qed.
Theorem L0_wloc : WLoc (orM lin3s2_level0.try_L0B lin3s2_level0.try_L0A).
Proof. apply orM_wloc; [exact L0B_wloc|exact L0A_wloc]. Qed.
Theorem AX_wloc : WLoc lin3s2_ax.try_AX.
Proof.
  apply (wloc_of _ _ lin3s2_ax.try_AX_sound). intros c c' k X H. destruct c as [[[q LL] s] RR].
  destruct q, s; redM lin3s2_ax.try_AX; try discriminate.
  destruct (lin3s2_level0.runs_eqb LL lin3s2_level0.LL0); [|discriminate].
  destruct (strip lin3s2_ax.AXloc RR) as [[|[[] g] Rr]|] eqn:E; try discriminate.
  rewrite (strip_app _ _ _ X E). cbv beta iota delta [app]. destruct (_ <=? g)%N; [|discriminate].
  injection H as <- <-. eexists. split; [reflexivity|]. apply denote_R, pushm_app_den.
Qed.
Lemma frame_one_wloc e : lin3s2_frame.FrameOK e -> WLoc (lin3s2_frame.frame_one e).
Proof.
  intro He. apply (wloc_of _ _ (fun c c' k => lin3s2_frame.frame_one_sound e c c' k He)).
  intros c c' k X H. destruct c as [[[q LL] s] RR]. redM lin3s2_frame.frame_one.
  destruct (_ && _ && _)%bool; [|discriminate].
  destruct (strip (lin3s2_frame.fR e) RR) as [[|[[] g] Rr]|] eqn:E; try discriminate.
  rewrite (strip_app _ _ _ X E). cbv beta iota delta [app]. destruct (_ <=? g)%N; [|discriminate].
  destruct (lin3s2_frame.fout e) as [[[q' L'] s'] R'].
  injection H as <- <-. eexists. split; [reflexivity|]. apply denote_R, pushm_app_den.
Qed.
Theorem frame_wloc tbl : Forall lin3s2_frame.FrameOK tbl -> WLoc (lin3s2_frame.try_frame tbl).
Proof.
  induction 1 as [|e tbl He _ IH]; [intros c c' k H; discriminate|].
  intros c c' k. cbn [lin3s2_frame.try_frame]. destruct (lin3s2_frame.frame_one e c) as [[c1 k1]|] eqn:E.
  - intro H. injection H as <- <-. exact (frame_one_wloc e He _ _ _ E).
  - exact (IH c c' k).
Qed.

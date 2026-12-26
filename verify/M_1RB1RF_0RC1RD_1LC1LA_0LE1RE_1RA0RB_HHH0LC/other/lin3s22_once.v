From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3r17_abs lin3r4_loc lin3s10_core lin3s10_phi lin3s11_abs lin3s12_sim lin3s15_lift lin3s16_abs lin3s16_ctrain lin3s17_fast lin3s5_absorb lin3s5_chain lin3s5_child.
From L3 Require Import lin3s19_end lin3s20_front lin3s20_junc lin3s21_fold.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_walk lin3b2_shift lin3s10_lm lin3s11_frame lin3s11_sim lin3s14_ltape lin3s14_lmove lin3s14_chain lin3s14_rfdesc lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep lin3s14_rsim lin3s16_sim lin3s18_vdesc lin3s11_chain lin3s13_ms48 lin3s15_sim lin3t_round lin3k_phi lin3b2_fast.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
From L3 Require Import lin3s22_ident lin3s13_fdacc.
From Coq Require Import ZArith.
Definition cfgOf (x : lscfg) : rcfg := let '((c, _), _) := x in c.
Lemma firstLz_app x : forall ms1 ms2,
  firstLz (ms1 ++ ms2) x = match firstLz ms1 x with Some r => Some r | None => firstLz ms2 x end.
Proof.
  induction ms1 as [|[i f] ms1 IH]; intro ms2; [reflexivity|].
  cbn [app firstLz]. destruct (f x); [reflexivity|apply IH].
Qed.
Lemma liftS_ext (f f' : smac) sc ZL : f sc = f' sc -> liftS f (sc, ZL) = liftS f' (sc, ZL).
Proof. intro H. destruct ZL; cbn [liftS]; [rewrite H|]; reflexivity. Qed.
Definition liftVv (v : lmv) (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : smac :=
  fun sc => let '(c, Z) := sc in
    if guard v then match g v c with Some (c', k) => Some ((c', Z), k) | None => None end else None.
Lemma liftVv_eq v g guard c Z : mklmvS c = Some v -> liftVv v g guard (c, Z) = liftV g guard (c, Z).
Proof. intro H. unfold liftVv, liftV. rewrite H. reflexivity. Qed.
Definition chainSv (v : lmv) : smac := fun sc =>
  let '(c, Z) := sc in
    if (rshortF 64 (vR v) && tail_eqb (vT v) tE)%bool then
    match vdec v with
    | Some (Fm, sm) =>
      if (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N &&
          list_nat_eqb (vDg v) (fst (phiv (vphi v) Fm sm)) && tail_eqb (vT v) (snd (phiv (vphi v) Fm sm)))%bool then
        match chainLoopS lin3s5_chain.fuH lin3s5_chain.fuR lin3s5_chain.fuK Fm sm (lin3s10_core.anaCC Fm sm) (vn v) (vR v) Z 0 with
        | (F', s', n', R', Z', O) => None
        | (F', s', n', R', Z', S _) =>
          let PS := lin3s10_phi.phiFNC F' s' in Some ((lm_out (vL0 v) n' (enc (fst PS)) (snd PS) R', Z'), 0%N)
        end
      else None
    | None => None
    end
    else None.
Lemma chainSv_eq v c Z : mklmvS c = Some v -> chainSv v (c, Z) = try_chainS (c, Z).
Proof. intro H. unfold chainSv, try_chainS. rewrite H. reflexivity. Qed.
Definition absorb_sv (v : lmv) : smac := fun sc =>
  let '(c, Z) := sc in
  match absR lin3s5_absorb.fuA lin3s5_absorb.fuL v with Some (c', k) => Some ((c', Z), k) | None => None end.
Lemma absorb_sv_eq v c Z : mklmvS c = Some v -> absorb_sv v (c, Z) = try_absorb_s (c, Z).
Proof. intro H. unfold absorb_sv, try_absorb_s. rewrite H. reflexivity. Qed.
Definition absorbSv (v : lmv) : smac := fun sc =>
  let '(c, Z) := sc in
    match vdec v with
    | Some (Fm, sm) =>
      if (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N &&
          list_nat_eqb (vDg v) (fst (phiv (vphi v) Fm sm)) && tail_eqb (vT v) (snd (phiv (vphi v) Fm sm)))%bool then
        match lin3r17_abs.absLoopS lin3s5_absorb.fuA lin3s5_absorb.fuL Fm sm (lin3s10_core.anaAC Fm sm) (vn v) (vR v) Z 0 with
        | (F', s', n', R', Z', O) => None
        | (F', s', n', R', Z', S _) =>
          let PS := lin3s10_phi.phiFNC F' s' in Some ((lm_out (vL0 v) n' (enc (fst PS)) (snd PS) R', Z'), 0%N)
        end
      else None
    | None => None
    end.
Lemma absorbSv_eq v c Z : mklmvS c = Some v -> absorbSv v (c, Z) = lin3r17_abs.try_absorbS (c, Z).
Proof. intro H. unfold absorbSv, lin3r17_abs.try_absorbS. rewrite H. reflexivity. Qed.
Definition absSvv (v : lmv) : smac := fun sc => let '(c, Z) := sc in lin3s16_abs.absSv lin3s5_absorb.fuA 4096 v Z.
Lemma absSvv_eq v c Z : mklmvS c = Some v -> absSvv v (c, Z) = lin3s16_abs.absS (c, Z).
Proof. intro H. unfold absSvv, lin3s16_abs.absS, lin3s16_abs.absSF. rewrite H. reflexivity. Qed.
Definition resume13v (v : lmv) : smac := fun sc => let '(c, Z) := sc in
  match res13X v c with Some (c', k) => Some ((c', Z), k) | None => None end.
Lemma resume13v_eq v c Z : mklmvS c = Some v -> resume13v v (c, Z) = try_resume13_s (c, Z).
Proof. intro H. unfold resume13v, try_resume13_s. rewrite H. reflexivity. Qed.
Definition m9v (v : lmv) : smac := fun sc => let '(c, Z) := sc in
  match m9X v c with Some (c', k) => Some ((c', Z), k) | None => None end.
Lemma m9v_eq v c Z : mklmvS c = Some v -> m9v v (c, Z) = try_m9_s (c, Z).
Proof. intro H. unfold m9v, try_m9_s. rewrite H. reflexivity. Qed.
Definition locRv (v : lmv) : lsmac := fun x =>
  match x with
  | ((c, _), _) =>
    if (lin3r4_loc.chshape c && (isSomeM (at_lm9_v v c) || isSomeM (walk_move c)))%bool then None else locB x
  end.
Lemma locRv_eq v c Z ZL : mklmvS c = Some v -> locRv v ((c, Z), ZL) = locR ((c, Z), ZL).
Proof. intro H. unfold locRv, locR. rewrite H. reflexivity. Qed.
Definition isNoneA {A : Type} (o : option A) : bool := match o with None => true | Some _ => false end.
Definition absFF (v : lmv) : bool :=
  match vdec v with
  | Some (Fm, sm) =>
    (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N &&
     list_nat_eqb (vDg v) (fst (phiv (vphi v) Fm sm)) && tail_eqb (vT v) (snd (phiv (vphi v) Fm sm)) &&
     len4 (vR v) && isNoneA (lin3s10_core.absOC Fm (lin3s10_core.anaAC Fm sm) (vR v)) &&
     isNoneA (lin3s11_abs.absorbStep3C lin3s5_absorb.fuA Fm sm (lin3s10_phi.phiFNC Fm sm) ((-2)%Z, 0%Z) (vR v)))%bool
  | None => false
  end.
Lemma absFF_s v c Z : mklmvS c = Some v -> absFF v = true -> try_absorb_s (c, Z) = None.
Proof.
  intros H HF. unfold try_absorb_s. rewrite H. unfold absR, absFF in *.
  destruct (vdec v) as [[Fm sm]|]; [|discriminate].
  apply andb_prop in HF as [HF H7]. apply andb_prop in HF as [HF H6]. apply andb_prop in HF as [HF H5].
  apply andb_prop in HF as [HF H4]. apply andb_prop in HF as [HF H3].
  rewrite HF. cbv zeta. rewrite H3, H4. cbn [andb].
  destruct lin3s5_absorb.fuL as [|f]; cbn [lin3s11_abs.absorbLoop8D]; [reflexivity|].
  destruct (lin3s10_core.absOC Fm (lin3s10_core.anaAC Fm sm) (vR v)); [discriminate|].
  destruct (lin3s11_abs.absorbStep3C lin3s5_absorb.fuA Fm sm (lin3s10_phi.phiFNC Fm sm) ((-2)%Z, 0%Z) (vR v)); [discriminate|].
  reflexivity.
Qed.
Lemma sstepA_gen fu F s a n R Z : len4 R = true -> lin3r17_abs.sstepA fu F s a n R Z = lin3r17_abs.genStepA fu F s a n R Z.
Proof.
  intro H. destruct R as [|r1 [|r2 [|r3 [|r4 R]]]]; try discriminate.
  unfold lin3r17_abs.sstepA. destruct Z as [|[r|p M] Z]; try reflexivity.
  destruct r1 as [[] G]; try reflexivity. destruct r2 as [[] six]; reflexivity.
Qed.
Lemma absFF_S v c Z : mklmvS c = Some v -> absFF v = true -> Z <> [] -> lin3r17_abs.try_absorbS (c, Z) = None.
Proof.
  intros H HF HZ. unfold lin3r17_abs.try_absorbS. rewrite H. unfold absFF in HF.
  destruct (vdec v) as [[Fm sm]|]; [|discriminate].
  apply andb_prop in HF as [HF H7]. apply andb_prop in HF as [HF H6]. apply andb_prop in HF as [HF H5].
  rewrite HF.
  destruct lin3s5_absorb.fuL as [|f]; cbn [lin3r17_abs.absLoopS]; [reflexivity|].
  destruct Z as [|z Z0]; [contradiction|].
  rewrite (sstepA_gen _ _ _ _ _ _ _ H5). unfold lin3r17_abs.genStepA. rewrite H5.
  destruct (lin3s10_core.absOC Fm (lin3s10_core.anaAC Fm sm) (vR v)); [discriminate|].
  destruct (lin3s11_abs.absorbStep3C lin3s5_absorb.fuA Fm sm (lin3s10_phi.phiFNC Fm sm) ((-2)%Z, 0%Z) (vR v)); [discriminate|].
  reflexivity.
Qed.
Lemma len4_lenGe R : len4 R = true -> lenGe 4 R = true.
Proof. destruct R as [|r1 [|r2 [|r3 [|r4 R]]]]; try discriminate. reflexivity. Qed.
Lemma absLoopS16_first fu f F s a n R Z st : lenGe 4 R = true -> lin3s10_core.absOC F a R = None ->
  lin3s11_abs.absorbStep3C fu F s (lin3s10_phi.phiFNC F s) ((-2)%Z, 0%Z) R = None ->
  lin3s16_abs.absLoopS fu (S f) F s a n R Z st = (F, s, n, R, Z, st).
Proof.
  intros H1 H2 H3. cbn [lin3s16_abs.absLoopS].
  assert (EF : lin3s16_abs.fill 8 R Z = (R, Z)) by (cbn [lin3s16_abs.fill]; rewrite H1; reflexivity).
  rewrite EF, H1. cbn [orb]. rewrite H2, H3. reflexivity.
Qed.
Lemma absFF_A v c Z : mklmvS c = Some v -> absFF v = true -> lin3s16_abs.absS (c, Z) = None.
Proof.
  intros H HF. unfold lin3s16_abs.absS, lin3s16_abs.absSF. rewrite H. unfold lin3s16_abs.absSv, absFF in *.
  destruct (vdec v) as [[Fm sm]|]; [|discriminate].
  apply andb_prop in HF as [HF H7]. apply andb_prop in HF as [HF H6]. apply andb_prop in HF as [HF H5].
  apply andb_prop in HF as [HF H4]. apply andb_prop in HF as [HF H3].
  rewrite HF. cbv zeta. rewrite H3, H4. cbn [andb].
  change 4096%nat with (S 4095).
  rewrite (absLoopS16_first _ _ _ _ _ _ _ _ _ (len4_lenGe _ H5)); [reflexivity| |].
  - destruct (lin3s10_core.absOC Fm (lin3s10_core.anaAC Fm sm) (vR v)); [discriminate|reflexivity].
  - destruct (lin3s11_abs.absorbStep3C lin3s5_absorb.fuA Fm sm (lin3s10_phi.phiFNC Fm sm) ((-2)%Z, 0%Z) (vR v)); [discriminate|reflexivity].
Qed.
Definition msA (v : lmv) : list (nat * lsmac) :=
  [ (600, wl 0); (402, walkS);
    (403, liftS (liftVv v (try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) lin3s14_rmac2.childG));
    (404, liftS (liftVv v try_bcovf_v lin3s14_rmac1.bcovfG)); (605, wlv v 5); (606, wlv v 6);
    (407, liftS (chainSv v)); (417, if rlen 16 (vR v) then noneL else liftS chainU);
    (408, liftS (liftVv v try_death3_v lin3s14_rmac1.deathG)); (609, wlv v 9); (610, wl 10); (611, wl 11); (612, wl 12);
    (613, wlv v 13);
    (415, liftS (liftVv v try_fdesc13_vA lin3s14_rfdesc.len3)); (416, liftS (liftVv v try_contact_v lin3s14_rmac1.contactG));
    (418, liftS (liftVv v try_iterV_v lin3s11_frame.iterG)); (619, wl19); (420, liftS sweepR) ]%nat.
Definition msB (v : lmv) : list (nat * lsmac) :=
  [ (421, liftS (absorb_sv v)); (437, liftS (absorbSv v)); (436, liftS (absSvv v)) ]%nat.
Definition msC (v : lmv) : list (nat * lsmac) :=
  [ (422, liftS (resume13v v)); (424, liftS (liftVv v try_ddj_v lin3s11_frame.ddjG));
    (426, liftS (liftVv v try_win_v lin3s14_rmac1.winG)); (427, locRv v); (499, liftS (m9v v)) ]%nat.
Definition msA0 (v : lmv) : list (nat * lsmac) :=
  [ (600, wl 0); (402, walkS); (403, liftS try_child10_s); (404, liftS try_bcovf_s); (605, wlv v 5); (606, wlv v 6);
    (407, liftS try_chainS); (417, if rlen 16 (vR v) then noneL else liftS chainU);
    (408, liftS try_death3_s); (609, wlv v 9); (610, wl 10); (611, wl 11); (612, wl 12); (613, wlv v 13);
    (415, liftS try_fdesc13_s); (416, liftS try_contact_s); (418, liftS try_iterV_s); (619, wl19);
    (420, liftS sweepR) ]%nat.
Definition msB0 : list (nat * lsmac) :=
  [ (421, liftS try_absorb_s); (437, liftS lin3r17_abs.try_absorbS); (436, liftS lin3s16_abs.absS) ]%nat.
Definition msC0 : list (nat * lsmac) :=
  [ (422, liftS try_resume13_s); (424, liftS try_ddj_s); (426, liftS try_win_s); (427, locR); (499, liftS try_m9_s) ]%nat.
Lemma msR25z_split v : msR25z v = msA0 v ++ msB0 ++ msC0.
Proof. reflexivity. Qed.
Ltac ent E :=
  cbn [fst snd]; split; [reflexivity|
    first [ exact (liftS_ext _ _ _ _ (liftVv_eq _ _ _ _ _ E))
          | exact (liftS_ext _ _ _ _ (chainSv_eq _ _ _ E))
          | exact (liftS_ext _ _ _ _ (absorb_sv_eq _ _ _ E))
          | exact (liftS_ext _ _ _ _ (absorbSv_eq _ _ _ E))
          | exact (liftS_ext _ _ _ _ (absSvv_eq _ _ _ E))
          | exact (liftS_ext _ _ _ _ (resume13v_eq _ _ _ E))
          | exact (liftS_ext _ _ _ _ (m9v_eq _ _ _ E))
          | exact (locRv_eq _ _ _ _ E)
          | match goal with |- ?a = ?a => exact (eq_refl a) end ]].
Lemma msA_eq v c Z ZL : mklmvS c = Some v -> firstLz (msA v) ((c, Z), ZL) = firstLz (msA0 v) ((c, Z), ZL).
Proof.
  intro E. apply firstLz_ext. unfold msA, msA0.
  repeat (apply Forall2_cons; [ent E|]). apply Forall2_nil.
Qed.
Lemma msC_eq v c Z ZL : mklmvS c = Some v -> firstLz (msC v) ((c, Z), ZL) = firstLz msC0 ((c, Z), ZL).
Proof.
  intro E. apply firstLz_ext. unfold msC, msC0.
  repeat (apply Forall2_cons; [ent E|]). apply Forall2_nil.
Qed.
Definition dispV (v : lmv) (x : lscfg) : option (nat * (lscfg * N)) :=
  match firstLz (msA v) x with
  | Some r => Some r
  | None =>
    if absFF v then firstLz (msC v) x
    else match firstLz (msB v) x with Some r => Some r | None => firstLz (msC v) x end
  end.
Lemma msB_eq v c Z ZL : mklmvS c = Some v -> Z <> [] ->
  (if absFF v then None else firstLz (msB v) ((c, Z), ZL)) = firstLz msB0 ((c, Z), ZL).
Proof.
  intros E HZ. destruct (absFF v) eqn:HF.
  - unfold msB0. cbn [firstLz].
    assert (H1 : liftS try_absorb_s ((c, Z), ZL) = None).
    { destruct ZL; cbn [liftS]; [rewrite (absFF_s v c Z E HF)|]; reflexivity. }
    assert (H2 : liftS lin3r17_abs.try_absorbS ((c, Z), ZL) = None).
    { destruct ZL; cbn [liftS]; [rewrite (absFF_S v c Z E HF HZ)|]; reflexivity. }
    assert (H3 : liftS lin3s16_abs.absS ((c, Z), ZL) = None).
    { destruct ZL; cbn [liftS]; [rewrite (absFF_A v c Z E HF)|]; reflexivity. }
    rewrite H1, H2, H3. reflexivity.
  - apply firstLz_ext. unfold msB, msB0.
    repeat (apply Forall2_cons; [ent E|]). apply Forall2_nil.
Qed.
Lemma dispV_eq v c Z ZL : mklmvS c = Some v -> Z <> [] ->
  dispV v ((c, Z), ZL) = firstLz (msR25z v) ((c, Z), ZL).
Proof.
  intros E HZ. unfold dispV. rewrite msR25z_split, !firstLz_app, (msA_eq v c Z ZL E), (msC_eq v c Z ZL E).
  destruct (firstLz (msA0 v) ((c, Z), ZL)); [reflexivity|].
  rewrite <- (msB_eq v c Z ZL E HZ). destruct (absFF v); reflexivity.
Qed.
Definition noLMP (ov : option lmv) (x : lscfg) : bool :=
  match x with
  | ((c, Z), []) => (negb (match Z with [] => true | _ => smallZ Z end) && isNoneO ov)%bool
  | _ => false
  end.
Lemma noLMP_eq x : noLMP (mklmvS (cfgOf x)) x = noLM x.
Proof. destruct x as [[c Z] ZL]. reflexivity. Qed.
Definition bigFEv (v : lmv) : bool :=
  match vdec v with
  | Some (FE Pb _, _) => (Nat.leb 300000 Pb && tail_eqb (vT v) tE)%bool
  | _ => false
  end.
Definition bigFEP (ov : option lmv) (x : lscfg) : bool :=
  match x with
  | ((c, _), []) => match ov with Some v => bigFEv v | None => false end
  | _ => false
  end.
Lemma bigFEP_eq x : bigFEP (mklmvS (cfgOf x)) x = bigFE x.
Proof. destruct x as [[c Z] ZL]. reflexivity. Qed.
Definition arrQP (ov : option lmv) (x : lscfg) : option (nat * N * N * list run) :=
  match x with
  | ((c, Z), []) =>
    match ov with
    | Some v =>
      match vdec v, vR v with
      | Some (FO q t1, s), (S0, G) :: Rt => if tail_eqb (vT v) t1 then Some (q, s, G, Rt) else None
      | _, _ => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma arrQP_eq x : arrQP (mklmvS (cfgOf x)) x = arrQ x.
Proof. destruct x as [[c Z] ZL]. reflexivity. Qed.
Definition pg21P (ov : option lmv) (x : lscfg) : bool :=
  match arrQP ov x with
  | Some (S P, _, G, _) => (N.shiftl 1 (N.of_nat (2 * P)) <=? G)%N
  | _ => false
  end.
Definition cg21P (ov : option lmv) (x : lscfg) : bool :=
  match arrQP ov x with
  | Some (S P, s, G, Rt) =>
      ((1 <=? P)%nat && lin3s17_fast.hasMarker Rt && (s <=? 2 * LpN (S P))%N)%bool
      && (lin3s10_core.usedFNC (FO (S P) t1) s s <=? G)%N
  | _ => false
  end.
Lemma pg21P_eq x : pg21P (mklmvS (cfgOf x)) x = pg21 x.
Proof. unfold pg21P, pg21. rewrite arrQP_eq. reflexivity. Qed.
Lemma cg21P_eq x : cg21P (mklmvS (cfgOf x)) x = cg21 x.
Proof. unfold cg21P, cg21. rewrite arrQP_eq. reflexivity. Qed.
Definition dangerP (ov : option lmv) (x : lscfg) : bool :=
  let '((c, _), _) := x in
  let '(_, _, _, RR) := c in
  (big62 RR && isNoneO ov && isNoneO (walk_move c) && negb (is_wc c))%bool.
Lemma dangerP_eq x : dangerP (mklmvS (cfgOf x)) x = danger x.
Proof. destruct x as [[[[[q LL] s] RR] Z] ZL]. reflexivity. Qed.
Definition liftLRP (ov : option lmv) (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : lsmac :=
  fun x => match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if lin3s14_lmove.len2 LL then
      match ov with
      | Some v => if guard v then match g v c with Some (c', k) => Some (((c', Z), ZL), k) | None => None end else None
      | None => None
      end
    else None
  end.
Lemma liftLRP_eq g guard x : liftLRP (mklmvS (cfgOf x)) g guard x = lin3s15_lift.liftLR g guard x.
Proof. destruct x as [[[[[q LL] s] RR] Z] ZL]. reflexivity. Qed.
Definition childLRTP (ov : option lmv) (tries : nat) : lsmac :=
  liftLRP ov (lin3s16_ctrain.try_childTF_v tries lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) lin3s14_rmac2.childG.
Lemma childLRTP_eq tries x : childLRTP (mklmvS (cfgOf x)) tries x = lin3s16_ctrain.childLRT tries x.
Proof. unfold childLRTP, lin3s16_ctrain.childLRT. apply liftLRP_eq. Qed.
Definition isBigCHP (ov : option lmv) : bool := match ov with Some v => lin3s12_sim.bigCH v | None => false end.
Definition pre26z (ov : option lmv) (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  match x with
  | ((c, Z), []) =>
    if isBigCHP ov then None else
    if (match Z with [] => true | _ => smallZ Z end) then None else
    match ov with
    | Some v => if guardLA lim v then None else dispV v x
    | None => None
    end
  | _ => None
  end.
Lemma pre26z_eq lim x : pre26z (mklmvS (cfgOf x)) lim x = pre25z lim x.
Proof.
  destruct x as [[c Z] ZL]. unfold pre26z, pre25z, cfgOf, isBigCHP, isBigCH. destruct ZL; [|reflexivity].
  destruct (mklmvS c) as [v|] eqn:E.
  2:{ destruct (match Z with [] => true | _ => smallZ Z end); reflexivity. }
  destruct (lin3s12_sim.bigCH v); [reflexivity|].
  destruct Z as [|z Z0]; [reflexivity|]. destruct (smallZ (z :: Z0)); [reflexivity|].
  destruct (guardLA lim v); [reflexivity|]. apply (dispV_eq v c (z :: Z0) [] E). discriminate.
Qed.
Definition front26 (ov : option lmv) (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  match vdescS x with
  | Some r => Some (341%nat, r)
  | None =>
    let pg := pg21P ov x in
    match (if pg then placeMoveSC x else None) with
    | Some (y, k) => Some (ixF 5 k, (y, 0%N))
    | None =>
      match (if cg21P ov x then crossMoveG x else None) with
      | Some (y, k) => Some (ixF 1 k, (y, 0%N))
      | None =>
      match (if pg then placeMoveC x else None) with
      | Some (y, k) => Some (ixF 2 k, (y, 0%N))
      | None =>
        match (if hasLeftNode x then deathB x else None) with
        | Some r => Some (338%nat, r)
        | None =>
          if dangerP ov x then None else
          match childLRTP ov 4 x with
          | Some r => Some (336%nat, r)
          | None => pre26z ov lim x
          end
        end
      end end
    end
  end.
Lemma front26_eq lim x : front26 (mklmvS (cfgOf x)) lim x = front25 lim x.
Proof. unfold front26, front25. rewrite pg21P_eq, cg21P_eq, dangerP_eq, childLRTP_eq, pre26z_eq. reflexivity. Qed.
Definition lmBranch (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  let ov := mklmvS (cfgOf x) in
  if noLMP ov x then
    match firstLz msN25 x with
    | Some r => Some r
    | None =>
      match lin3s16_abs.peelL x with
      | Some r => Some (340%nat, r)
      | None => if bigEx x then None else tail20 lim x
      end
    end
  else
    match liftS juncS x with
    | Some r => Some (425%nat, r)
    | None =>
    match (if bigFEP ov x then firstLz msBig x else None) with
    | Some r => Some r
    | None =>
      match front26 ov lim x with
      | Some r => Some r
      | None => tail20 lim x
      end
    end end.
Definition moveL23p (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  match retN x with
  | Some r => Some (628%nat, r)
  | None =>
  match peelV x with
  | Some r => Some (340%nat, r)
  | None =>
  match peelSw x with
  | Some r => Some (340%nat, r)
  | None => lmBranch lim x
  end end end.
Theorem moveL23p_eq lim x : moveL23p lim x = moveL23i lim x.
Proof.
  unfold moveL23p, moveL23i, lmBranch. cbv zeta. rewrite noLMP_eq, bigFEP_eq, front26_eq. reflexivity.
Qed.
Definition moveL26 (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  match peelA x with
  | Some r => Some (340%nat, r)
  | None =>
    match moveL23p lim x with
    | Some (j, (y, k)) => Some (j, (foldL foldMin y, k))
    | None => None
    end
  end.
Theorem moveL26_eq lim x : moveL26 lim x = moveL24 lim x.
Proof. unfold moveL26. rewrite moveL23p_eq. exact (moveL25_eq lim x). Qed.
Theorem moveL26_sound lim x j y k : moveL26 lim x = Some (j, (y, k)) -> LB (sdenL x) (sdenL y) k.
Proof. rewrite moveL26_eq. apply moveL24_sound. Qed.

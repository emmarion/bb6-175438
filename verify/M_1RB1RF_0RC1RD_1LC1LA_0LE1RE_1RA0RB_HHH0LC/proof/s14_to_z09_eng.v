(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_c4_cchild c1_to_e25_sim c1_to_z09_cross c1_to_z09_fold
 c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d20_to_d39_inst d27_to_e65_tail d31_to_e16_pi d40_to_r20_jumpc e12_to_e17_bval
 e16_to_e16_chk e17_to_e19_step e17_to_f74_low e3_to_e25_win5 e4_to_scout1_wlift r13_to_r13_tlaw r13_to_s11_train r17_to_r17_abs r3_junc_to_macro
 r6_to_r20_mtab s2_f1_to_f1 s5_to_s6_dd s9_to_s10_phi s_collision_to_shed z09_fin_to_m9.
From L3 Require lin3z09_land.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3z04_vd2.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s3_ret lin3s11_tape lin3s11_frame lin3s14_ltape
 lin3s14_lmove lin3s5_vdesc lin3c4_cvd lin3e47_frame lin3z04_vdsum lin3s14_rsim.
Definition vdesc_outF (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (G : N) (Rt : option (list run)) : option (rcfg * N) :=
  match decodeW Dg T with
  | Some (FVO q, s) =>
    if (Nat.leb 2 q && N.leb s (2 * LpN q) && list_nat_eqb Dg (fst (lin3e1b_fastphi2.phiVONW2 q s)) &&
        tail_eqb T (snd (lin3e1b_fastphi2.phiVONW2 q s)))%bool then
      match vdescF q q s n G 0%N [] with
      | (q', s', n', A', acc') =>
        if Nat.ltb q' q then
          Some (lm_out (stackN acc' ++ L0) n' (XVF q' s') (TVF q' s')
                  (match Rt with Some Rr => pushn S0 (G - A')%N Rr | None => [] end), 0%N)
        else None
      end
    else None
  | _ => None
  end.
Lemma vdesc_outF_eq n L0 Dg T G Rt : vdesc_outF n L0 Dg T G Rt = vdesc_outT n L0 Dg T G Rt.
Proof.
  unfold vdesc_outF, vdesc_outT. destruct (decodeW Dg T) as [[[q Tq|q Tq|q|q] s]|]; try reflexivity.
  rewrite vdescF_eq. reflexivity.
Qed.
Definition vd2S (x : lscfg) : option (lscfg * N) :=
  match x with
  | (((C, LL, S1, RR), Z), []) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: r :: Rt) =>
          match vdesc_outF n L0 Dg T G (Some (r :: Rt)) with Some (c, k) => Some (((c, Z), []), k) | None => None end
        | _ => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma vdesc_outT_app n L0 Dg T G r Rt X c k : vdesc_outT n L0 Dg T G (Some (r :: Rt)) = Some (c, k) ->
  vdesc_outT n L0 Dg T G (Some ((r :: Rt) ++ X)) = Some (appR c X, k).
Proof.
  unfold vdesc_outT. destruct (decodeW Dg T) as [[[q Tq|q Tq|q|q] s]|]; try discriminate.
  destruct (_ && _)%bool; [|discriminate].
  destruct (lin3c4_cvd.vdescT q q s n G 0%N []) as [[[[q' s'] n'] A'] acc']. destruct (Nat.ltb q' q); [|discriminate].
  intro H. injection H as <- <-. rewrite lm_out_app, <- pushn_app by discriminate. reflexivity.
Qed.
Theorem vd2S_sound : LSound vd2S.
Proof.
  intros x y k. destruct x as [[[[[q LL] s] RR] Z] ZL]. destruct q, s; cbn [vd2S]; try discriminate; destruct ZL; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [R'|] eqn:E2; [|discriminate].
  destruct R' as [|[[] G] [|r Rt]]; try discriminate.
  rewrite vdesc_outF_eq. destruct (vdesc_outT n L0 Dg T G (Some (r :: Rt))) as [[c1 k1]|] eqn:E3; [|discriminate].
  intro H. injection H as <- <-.
  apply (vdesc_outT_app _ _ _ _ _ _ _ (matI Z)) in E3. rewrite vdesc_outT_eq in E3.
  pose proof (vdesc_out_sound n L0 Dg T G _ _ _ ((S0, G) :: (r :: Rt) ++ matI Z) E3 eq_refl) as R.
  rewrite !sdenL_nil. change (LB (denote (C, LL, S1, RR ++ matI Z)) (denote (appR c1 (matI Z))) k1).
  rewrite (lm_in LL (RR ++ matI Z) n L0 (enc Dg) T _ E1 (strip_app _ _ _ (matI Z) E2)). exact R.
Qed.
End lin3z04_vd2.

Module lin3z04_vdstruct.
Import Lia Individual62 ES_v3 lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s3_ret lin3s11_tape lin3s14_ltape
 lin3s14_lmove lin3s5_vdesc lin3c4_cvd lin3e47_frame lin3z04_vdsum lin3z04_vd2 List Arith NArith Bool ListNotations.
Local Open Scope N_scope.
Lemma tok_LpF q : 6 * lin3e0_fastphi.LpF q + 2 = tok q.
Proof. rewrite tok_eq, lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Lemma vall_toks q : forall L P M acc L' P' M' acc', (1 <= q)%nat -> vall q L (tok q) P M acc = Some (L', P', M', acc') ->
  acc' = toksN 2 (q - 1) ++ acc.
Proof.
  induction q as [|q IH]; intros L P M acc L' P' M' acc' Hq H; [lia|]. destruct q as [|q].
  - cbn [vall] in H. injection H as _ _ _ <-. reflexivity.
  - rewrite vall_S in H by lia. destruct (lin3s9_fresh.findp 64 1 (S (S q))) as [p|]; [|discriminate].
    destruct (_ <=? _); [|discriminate]. rewrite <- (tok_dbl (S q)), !N.div2_double in H.
    apply IH in H; [|lia]. subst acc'. rewrite tok_dbl. replace (S (S q) - 1)%nat with ((S q - 1) + 1)%nat by lia.
    rewrite toksN_add, <- app_assoc. replace (2 + (S q - 1))%nat with (S (S q)) by lia. reflexivity.
Qed.
Definition vdrop (q : nat) (s G : N) : option (N * N) :=
  match lin3s13_vfresh.vflevelBF q s with
  | Some b =>
    let q1 := (q - 1)%nat in let L := lin3e0_fastphi.LpF q1 in let tk := 6 * L + 2 in
    match vallN q1 (N.of_nat q1) L tk 0 0 [] with
    | Some (L', P, M, _) => let S0 := geo tk + P in let E := b + (S0 - M) in
      if M <=? S0 then if E <=? G then Some (2 * L' - 2, E) else None else None
    | None => None
    end
  | None => None
  end.
Lemma vall_acc q : forall L tk P M acc acc2 L' P' M' r, vall q L tk P M acc = Some (L', P', M', r) -> exists r2, vall q L tk P M acc2 = Some (L', P', M', r2).
Proof.
  induction q as [|q IH]; intros L tk P M acc acc2 L' P' M' r H; [cbn in *; injection H as <- <- <- _; eexists; reflexivity|].
  destruct q as [|q]; [cbn in *; injection H as <- <- <- _; eexists; reflexivity|].
  rewrite vall_S in H |- * by lia. destruct (lin3s9_fresh.findp 64 1 (S (S q))); [|discriminate]. destruct (_ <=? _); [|discriminate].
  exact (IH _ _ _ _ _ _ _ _ _ _ H).
Qed.
Lemma vdrop_ok q s n G s' E : (3 <= q)%nat -> vdrop q s G = Some (s', E) ->
  lin3c4_cvd.vdescT q q s n G 0 [] = (1%nat, s', 2, E, toksN 2 (q - 2) ++ [2; 6 + 3 * s + n]).
Proof.
  intros Hq H. unfold vdrop in H. destruct (lin3s13_vfresh.vflevelBF q s) as [b|] eqn:Eb; [|discriminate]. cbv zeta in H.
  rewrite vallN_eq in H. remember (6 * lin3e0_fastphi.LpF (q - 1) + 2) as tk eqn:Etk.
  destruct (vall _ _ _ _ _ _) as [[[[L' P] M] r]|] eqn:Ev; [|discriminate].
  remember (geo tk + P - M) as B0 eqn:EB0.
  destruct (N.leb_spec M (geo tk + P)) as [H1|]; [|discriminate].
  destruct (N.leb_spec (b + B0) G) as [H2|]; [|discriminate]. injection H as <- <-.
  apply (vall_acc _ _ _ _ _ _ [2; 6 + 3 * s + n]) in Ev as [r2 Ev].
  assert (HT := Ev). rewrite Etk, tok_LpF in HT. apply vall_toks in HT; [|lia].
  assert (H3 : (1 <= q - 1)%nat) by lia. destruct (vall_spec _ _ _ _ _ _ _ _ _ _ H3 Ev) as (B & HB & HF).
  assert (EB : B0 = B) by (rewrite EB0, Etk, (geo_eq _ H3), <- Etk; clear - HB; lia). clear EB0. subst B0.
  assert (Hf : exists f, q = S f) by (exists (q - 1)%nat; lia). destruct Hf as [f Ef].
  rewrite Ef at 1. cbn [lin3c4_cvd.vdescT]. replace (Nat.leb 2 q) with true by (symmetry; apply Nat.leb_le; lia). rewrite Eb.
  rewrite N.add_0_l. replace (b <=? G) with true by (symmetry; apply N.leb_le; lia). cbv zeta. rewrite <- Etk.
  rewrite HF by lia. rewrite HT. replace (q - 1 - 1)%nat with (q - 2)%nat by lia. reflexivity.
Qed.
Definition vdesc_outS (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (G : N) (Rr : list run) : option (rcfg * list litem) :=
  match decodeW Dg T with
  | Some (FVO q, s) =>
    if (Nat.leb 5 q && N.leb s (2 * LpN q) && list_nat_eqb Dg (fst (lin3e1b_fastphi2.phiVONW2 q s)) &&
        tail_eqb T (snd (lin3e1b_fastphi2.phiVONW2 q s)))%bool then
      match vdrop q s G with
      | Some (s', e) => Some (lm_out (stackN (toksN 2 1)) 2 (XVF 1 s') (TVF 1 s') (pushn S0 (G - e) Rr),
                              [LTok 3 (q - 3); LRuns (stackN [2; 6 + 3 * s + n] ++ L0)])
      | None => None
      end
    else None
  | _ => None
  end.
Lemma vdesc_outS_ok n L0 Dg T G Rr c ZL : vdesc_outS n L0 Dg T G Rr = Some (c, ZL) ->
  vdesc_outT n L0 Dg T G (Some Rr) = Some (appL c (matL ZL), 0).
Proof.
  unfold vdesc_outS, vdesc_outT. destruct (decodeW Dg T) as [[[q Tq|q Tq|q|q] s]|]; try discriminate.
  destruct (_ && _)%bool eqn:Eb; [|discriminate]. do 3 apply andb_prop in Eb as [Eb ?]. apply Nat.leb_le in Eb.
  replace (Nat.leb 2 q) with true by (symmetry; apply Nat.leb_le; lia). rewrite H1, H0, H. cbn [andb].
  destruct (vdrop q s G) as [[s' e]|] eqn:Ed; [|discriminate]. intro HH. injection HH as <- <-.
  rewrite (vdrop_ok q s n G s' e ltac:(lia) Ed). replace (Nat.ltb 1 q) with true by (symmetry; apply Nat.ltb_lt; lia).
  rewrite lin3s14_fdesc.lm_out_appL. do 3 f_equal. cbn [matL]. rewrite app_nil_r.
  replace (q - 2)%nat with (1 + (q - 3))%nat by lia. rewrite toksN_add, !stackN_app, <- !app_assoc. reflexivity.
Qed.
Definition vd3S (x : lscfg) : option (lscfg * N) :=
  match x with
  | (((C, LL, S1, RR), Z), []) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: r :: Rt) =>
          match vdesc_outS n L0 Dg T G (r :: Rt) with Some (c, ZL) => Some (((c, Z), ZL), 0) | None => None end
        | _ => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma vd3S_vd2S x y k : vd3S x = Some (y, k) -> exists y2, vd2S x = Some (y2, k) /\ sdenL y2 = sdenL y.
Proof.
  destruct x as [[[[[q LL] s] RR] Z] ZL]. destruct q, s; cbn [vd3S vd2S]; try discriminate; destruct ZL; try discriminate.
  destruct (left_split LL) as [[n L0]|]; [|discriminate]. destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip _ RR) as [[|[[] G] [|r Rt]]|]; try discriminate.
  destruct (vdesc_outS n L0 Dg T G (r :: Rt)) as [[c ZL]|] eqn:Eo; [|discriminate]. intro H. injection H as <- <-.
  apply vdesc_outS_ok in Eo. rewrite vdesc_outF_eq, Eo. eexists. split; [reflexivity|]. rewrite sdenL_nil. reflexivity.
Qed.
Theorem vd3S_sound : LSound vd3S.
Proof. intros x y k H. destruct (vd3S_vd2S _ _ _ H) as (y2 & Ey & D). rewrite <- D. exact (vd2S_sound _ _ _ Ey). Qed.
Import lin3b2_shift lin3s14_fb lin3s14_rmac2 lin3s15_lift.
Definition bigBlk (s : Sym) (RR : list run) : bool :=
  match RR with
  | (b, n) :: t => if sym_eqb b s then ((64 <=? n) || match t with (_, m) :: _ => 64 <? m | [] => false end)%bool else 64 <? n
  | [] => false
  end.
Definition fb2L (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  if bigBlk s RR then if is_wc c then fb2 c else if (hasNZ LL && rlen 2 RR && hasNZ RR)%bool then macro c else None
  else fb2 c.
Theorem fb2L_sound c c' k X Y : fb2L c = Some (c', k) -> LB (denote (appR (appL c X) Y)) (denote (appR (appL c' X) Y)) k.
Proof.
  destruct c as [[[q LL] s] RR]. unfold fb2L. destruct (bigBlk s RR); [|apply fb2_sound].
  destruct (is_wc _); [apply fb2_sound|]. destruct (hasNZ LL && rlen 2 RR && hasNZ RR)%bool eqn:HG; [|discriminate].
  apply andb_prop in HG as [HG HNR]. apply andb_prop in HG as [HNL _].
  intro Em. exists (N.to_nat k). split; [lia|]. apply macro_sound. cbn [appL appR].
  rewrite (macro_appR q (LL ++ X) s RR Y HNR), (macro_appL _ _ _ _ X _ _ HNL Em). reflexivity.
Qed.
Definition fb2S (x : lscfg) : option (lscfg * N) :=
  match x with ((c, Z), ZL) => match fb2L c with Some (c', k) => Some (((c', Z), ZL), k) | None => None end end.
Theorem fb2S_sound : LSound fb2S.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. cbn [fb2S]. destruct (fb2L c) as [[c1 k1]|] eqn:Eo; [|discriminate].
  intro H. injection H as <- <- <- <-. cbn [sdenL]. unfold sden. exact (fb2L_sound _ _ _ _ _ Eo).
Qed.
Definition lift0 (m : rcfg -> option (rcfg * N)) (x : lscfg) : option (lscfg * N) :=
  match x with ((c, []), []) => match m c with Some (c', k) => Some (((c', []), []), k) | None => None end | _ => None end.
Lemma lift0_sound m : (forall c c' k, m c = Some (c', k) -> LB (denote c) (denote c') k) -> LSound (lift0 m).
Proof.
  intros Hm [[c Z] ZL] [[c' Z'] ZL'] k. destruct Z; [|discriminate]. destruct ZL; [|discriminate]. cbn [lift0].
  destruct (m c) as [[c1 k1]|] eqn:Eo; [|discriminate]. intro H. injection H as <- <- <- <-. rewrite !sdenL_nil, !sden_nil. exact (Hm _ _ _ Eo).
Qed.
End lin3z04_vdstruct.

Module lin3s14_rbase.
Import lin3b2_rle lin3b2_sim lin3s11_frame.
Lemma rest_take_app R u R3 X : rest_take R u = Some R3 -> R3 <> [] -> rest_take (R ++ X) u = Some (R3 ++ X).
Proof.
  unfold rest_take. destruct R as [|[[] g] R'']; intros H HN.
  - injection H as <-. congruence.
  - cbn [app]. destruct (u <=? g)%N.
    + injection H as <-. destruct (N.eqb_spec (g - u) 0) as [E|E].
      * rewrite E in *. cbn [pushn] in *. reflexivity.
      * rewrite (pushn_app S0 (g - u) R'' X); [reflexivity|]. intro E2. subst R''.
        destruct (g - u)%N; [lia|]. cbn in HN. congruence.
    + destruct R''; [injection H as <-; congruence|discriminate].
  - cbn [app]. destruct (u =? 0)%N; [injection H as <-; reflexivity|discriminate].
Qed.
End lin3s14_rbase.

Module lin3z09_abs.
(* Over the word map lin3z09_blkw.blkY (constant work per letter). *)
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s4_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s14_rsim lin3s19_end lin3s20_junc
 lin3s21_fold lin3e0_sim7 lin3s10_lm lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep lin3s14_rfdesc lin3s14_fb lin3s14_sim lin3s17_sim lin3s18_vdesc
 lin3r_rules lin3b2_walk lin3b2_shift lin3s11_chain lin3r_round lin3t_round lin3k_phi lin3b2_fast lin3s17_cross lin3t_rules lin3e12_ret lin3e17_ret
 lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_place lin3e20_zone lin3e20_asc lin3e11_left lin3s22_ident lin3s13_fdacc lin3e44_reach lin3e46_kern
 lin3e47_chain lin3e47_frame lin3s14_ffast lin3s14_fdesc lin3s11_train lin3r13_tlaw lin3r13_train lin3r14_win lin3r14_train lin3r14_mf lin3s7_blk
 lin3s7_cells lin3s7_child lin3s8_bor lin3s8_chain lin3s8_absorb lin3z09_reg lin3z09_win.
Set Warnings "-abstract-large-number".
Import lin3s10_core lin3e47_fast lin3c6_eng lin3z09_blkw lin3z09_h2 lin3z09_fin.
Definition anaAH (Fm : fam) (s : N) : option lin3s7_child.fstate :=
  match lin3s8_absorb.famPT Fm with
  | Some P =>
    let LP := lin3e0_fastphi.LpF P in
    let V := (s + 1)%N in
    let xr := match Fm with
              | FO _ _ => if (V <=? LP)%N then (true, (V - 1)%N) else (false, (V - LP - 1)%N)
              | _ => (true, V)
              end in
    let xm := fst xr in let rho := snd xr in
    if ((rho <? LP)%N && (lin3s8_absorb.vOf Fm xm LP rho =? V)%N && Nat.leb 2 P)%bool then
      let W := blkY P rho in
      if (lin3s7_blk.nfb (removelast W) && lin3s8_absorb.isDp (last W pA))%bool
      then Some (LP, xm, rho, lin3s7_blk.sD W, pDp) else None
    else None
  | None => None
  end.

Definition trainStepAD (F : fam) (a : fstate) (p0 k : nat) : option (N * fam * N * fstate) :=
  let '(LP, xm, rho, Dv, b) := a in
  if (if isAbsFam F then if Nat.leb 2 (fsP F) then if isDp b then trainChkY (fsP F) (3 * rho - Dv) Dv pDp (S p0) (S k) else false else false else false) then
    let '(rho', Dv') := regStateF (fsP F) rho Dv pDp (S p0) (S k) in
    let F' := famSn (S k) F in
    let LP' := lin3e0_fastphi.LpF (fsP F + S k) in
    Some ((gS2C (S p0) (S k) + Dv - Dv' - bD pDp)%N, F', (vOf F' xm LP' rho' - 1)%N, (LP', xm, rho', Dv', pDp))
  else None.
Lemma trainStepAD_eq F a p0 k : trainStepAD F a p0 k = lin3r17_abs.trainStepA F a p0 k.
Proof. destruct a as [[[[LP xm] rho] Dv] b]. unfold trainStepAD, lin3r17_abs.trainStepA. rewrite trainChkY_eq.
  destruct (isAbsFam F); [|reflexivity]. destruct (Nat.leb 2 (fsP F)); [|reflexivity]. destruct (isDp b); reflexivity. Qed.
End lin3z09_abs.

Module lin3z09_aw.
(* Aend (609) with a linear-time word value, and win (426) with a lazy split search.
   beY / rvalY / rhoTY = lin3s12_aend.BEc / rvalF / rhoTF (base-4 digits written as constructors: BEc multiplies the growing number every 16 letters);
   try_aendY = lin3s13_reent.try_aend4_vF13;  wtryY = lin3r4_win.wtry (whose let evaluates all 24 splits under vm_compute);  try_winY = lin3r4_win.try_win. *)
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s4_sim lin3s10_lm lin3d32_rho lin3d32_climb
 lin3d32_dd lin3s12_aend lin3s13_reent lin3z09_reg.
Local Open Scope Z_scope.
Fixpoint beY (u : list ps) (v : N) : N :=
  match u with [] => v | x :: u' => beY u' (match x with lin3k_phi.pA => dc3 v | pB => dc2 v | pC => dc1 v | _ => dc0 v end) end.
Lemma beY_ok u : forall v, Z.of_N (beY u v) = Z.of_N v * 4 ^ Z.of_nat (length u) + BE u.
Proof.
  induction u as [|x u IH]; intro v; [cbn; lia|]. cbn [beY BE length]. rewrite IH. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  destruct (dc_ok v) as (E0 & E1 & E2 & E3).
  destruct x; cbn [cX]; rewrite ?E0, ?E1, ?E2, ?E3, ?N2Z.inj_add, ?N2Z.inj_mul; ring.
Qed.
Definition rvalY (w : list ps) : Z :=
  let '(u, r) := splitR w in
  Z.of_N (dv3 (Z.to_N (Z.of_N (rp0 (S (length r)) (beY u 0)) - Cs u))) + Es u + r0 r.
Lemma rp0_pow n : forall v, Z.of_N (rp0 n v) = Z.of_N v * 4 ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; intro v; [cbn; lia|]. cbn [rp0]. rewrite IH. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  destruct (dc_ok v) as (E0 & _). rewrite E0, N2Z.inj_mul. ring.
Qed.
Lemma rvalY_eq w : rvalY w = rvalF w.
Proof.
  unfold rvalY, rvalF. destruct (splitR w) as [u r]. rewrite dv3_eq, rp0_pow, beY_ok, BEc_eq. do 5 f_equal.
  rewrite Nat2Z.inj_succ. unfold Z.succ. cbn [Z.of_N]. ring.
Qed.
Definition rhoTY (w : list ps) : option (Z * Z) := if validF w then Some (rvalY w, Z.of_N (LpN (length w))) else None.
Lemma rhoTY_eq w : rhoTY w = rhoTF w.
Proof. unfold rhoTY, rhoTF. rewrite rvalY_eq. reflexivity. Qed.
Fixpoint firstOKY (P : nat) (f : Z) (cs : list (nat * list ps)) : option (nat * list ps) :=
  match cs with
  | [] => None
  | (h, w) :: cs' =>
      match rhoTY w with
      | None => firstOKY P f cs'
      | Some (r, l) =>
          let g := (UdF P h w r l + f)%Z in
          if (Nat.eqb (length w) P) && (Nat.leb h 1) && negb (hasBp w) && ((g =? 0)%Z || (g =? 2)%Z) then
            match outWG h w (Z.to_nat g) with Some o => Some o | None => firstOKY P f cs' end
          else firstOKY P f cs'
      end
  end.
Lemma firstOKY_eq P f cs : firstOKY P f cs = firstOKG P f cs.
Proof. induction cs as [|[h w] cs IH]; [reflexivity|]. cbn [firstOKY firstOKG]. rewrite rhoTY_eq, IH. reflexivity. Qed.
Definition firstOKLY (P : nat) (f : Z) : option (nat * list ps) :=
  match firstOKY P f (candF1 P f) with Some o => Some o | None => firstOKY P f (candF2 P f) end.
Fixpoint climbY (P : nat) (f : Z) (Hz : list Z) (o : nat * list ps) : option (nat * Z * (nat * list ps)) :=
  match Hz with
  | [] => Some (P, f, o)
  | H :: Hz' =>
      if andb (andb (Z.leb f 2) (Z.even f)) (Z.leb 4 H) then
        match firstOKLY P f with None => None | Some o' => climbY (S P) (4 * f + H - 4)%Z Hz' o' end
      else None
  end.
Lemma climbY_eq Hz : forall P f o, climbY P f Hz o = climbChkG P f Hz o.
Proof.
  induction Hz as [|H Hz IH]; intros P f o; [reflexivity|]. cbn [climbY climbChkG]. destruct (andb _ _); [|reflexivity].
  unfold firstOKLY, firstOKL. rewrite !firstOKY_eq. destruct (match firstOKG P f (candF1 P f) with Some o => Some o | None => _ end); [apply IH|reflexivity].
Qed.
Definition aendChkY (P : nat) (f : Z) (q k : nat) : option (list ps * Z * nat) :=
  match climbY P f (hcZ q) (0%nat, []) with
  | Some (Pt, ft, (h, w)) => if andb (Z.leb ft 2) (Z.eqb (ft mod 4) 2) then ddChk Pt ft h w k else None
  | None => None
  end.
Lemma aendChkY_eq P f q k : aendChkY P f q k = aendChkG P f q k.
Proof. unfold aendChkY, aendChkG. rewrite climbY_eq. reflexivity. Qed.
Local Close Scope Z_scope.
Definition try_aendY (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if N.eqb (vn v) 2 then
    let P := vP v in
    if (vmem v && tail_eqb (vT v) t1)%bool then
    match vR v with
    | (S0, G) :: Rt =>
      let q0 := (lin3m2_rcfg.nmk Rt - 1)%nat in
      match lin3s4_aend.hcm q0 Rt with
      | Some ((S0, Gd) :: Rr) =>
        match aendChkY P ((Z.of_N G - lin3s9_uo.UoQ P) + c1F13 P)%Z q0 2 with
        | Some (wb, _, u) =>
          if (N.of_nat (4 + u) <=? Gd)%N then
            let XB := (2 :: dg wb ++ [0])%nat in
            Some (outY (vL0 v) (lin3m2_rcfg.nBN (vDg v) XB G q0 u) XB tE (pushn S0 (Gd - N.of_nat (4 + u)) Rr), 0%N)
          else None
        | None => None
        end
      | _ => None
      end
    | _ => None
    end
    else None
  else None.
Lemma try_aendY_eq v c : try_aendY v c = try_aend4_vF13 v c.
Proof.
  unfold try_aendY, try_aend4_vF13. destruct (N.eqb (vn v) 2); [|reflexivity]. cbv zeta. destruct (_ && _)%bool; [|reflexivity].
  destruct (vR v) as [|[[] G] Rt]; try reflexivity. destruct (lin3s4_aend.hcm _ Rt) as [[|[[] Gd] Rr]|]; try reflexivity.
  rewrite aendChkY_eq. destruct (aendChkG _ _ _ _) as [[[wb z] u]|]; [|reflexivity]. rewrite outY_eq. reflexivity.
Qed.

(* ---------- win ---------- *)
Fixpoint wtryY (cnt : nat) (Ds : list nat) (lD : nat) (L : nat) (T : tailT) (W : list Sym)
  : option (list nat * list nat * (nat * list nat * tailT * nat * N)) :=
  match cnt with
  | O => None
  | S c =>
    let a := lD - L in
    let U := firstn a Ds in
    if forallb (fun x => x <=? 1) U then
      let Ld := skipn a Ds in
      match lin3r4_win.wres Ld T W with
      | Some x => Some (U, Ld, x)
      | None => if L <? lD then wtryY c Ds lD (L + 2) T W else None
      end
    else if L <? lD then wtryY c Ds lD (L + 2) T W else None
  end.
Lemma wtryY_eq cnt : forall Ds L T W, wtryY cnt Ds (length Ds) L T W = lin3r4_win.wtry cnt Ds L T W.
Proof.
  induction cnt as [|c IH]; intros Ds L T W; [reflexivity|]. cbn [wtryY lin3r4_win.wtry]. rewrite IH. reflexivity.
Qed.
Definition try_winY (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vDg v with
  | 2 :: Ds =>
    match lin3r4_win.wordW lin3r4_win.WRUNS (vR v) with
    | Some W =>
      if match W with [] => match decodeY (vDg v) (vT v) with None => true | Some _ => false end | _ => true end then
      match strip W (vR v) with
      | Some R'' =>
        match wtryY lin3r3_macro.JTRIES Ds (length Ds) 7 (vT v) (lin3r3_macro.rcells W) with
        | Some (U, _, (K, Ld', T', z, k)) =>
          match rest_take R'' (N.of_nat (K * lin3r3_junc.ZR)) with
          | Some R3 => Some (outY (vL0 v) (vn v + N.of_nat (3 * K)) (2 :: U ++ Ld') T' (pushn S0 (N.of_nat z) R3), k)
          | None => None
          end
        | None => None
        end
      | None => None
      end
      else None
    | None => None
    end
  | _ => None
  end%nat.
Lemma try_winY_eq c v : mklmv c = Some v -> try_winY v c = lin3r4_win.try_win c.
Proof.
  intro H. lmopen H. unfold try_winY, lin3r4_win.try_win. lmred. lmrw. destruct Dg as [|[|[|[|d]]] Ds]; try reflexivity.
  destruct (lin3r4_win.wordW _ _) as [W|]; [|reflexivity]. unfold lin3r4_win.wguard. rewrite decodeY_eq.
  match goal with |- (if ?b then _ else _) = _ => destruct b end; [|reflexivity].
  destruct (strip W _) as [R2|]; [|reflexivity]. rewrite wtryY_eq.
  destruct (lin3r4_win.wtry _ _ _ _ _) as [[[U Ld] [[[[K Ld'] T'] z] k]]|]; [|reflexivity].
  destruct (rest_take _ _) as [R3|]; [|reflexivity]. rewrite outY_eq. reflexivity.
Qed.
End lin3z09_aw.

Module lin3z09_child.
(* Over the word map lin3z09_blkw.blkY (constant work per letter). *)
(* ---------- the head of child over the linear word map ---------- *)
Import Lia ES_v3 lin3t_rules lin3t_lang lin3e1b_sim9 lin3s2_train lin3s5_child lin3c2_coll lin3d31_child lin3s7_blk Individual62 lin3r_rules
 lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s4_sim lin3s10_phi lin3s10_core lin3s10_lm
 lin3s7_cells lin3s7_child lin3s8_bor lin3m3_child lin3s11_tape lin3r13_tlaw lin3r14_win lin3r14_train lin3r14_mf lin3s11_train lin3s15_child
 lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s14_rmac2 lin3s15_lift lin3s16_ctrain lin3z09_blkw lin3z09_h2 lin3z09_kern lin3z09_win lin3z09_fin List
 Arith NArith ZArith Bool lin3z09_reg ListNotations.
Definition phiENX (P : nat) (rho : N) : list nat := (2 :: dgE P rho [0])%nat.
Lemma phiENX_eq P rho : phiENX P rho = lin3e1b_fastphi2.phiENW2 P rho.
Proof. unfold phiENX, lin3e1b_fastphi2.phiENW2. rewrite dgE_eq, <- blkY_eq, blkY_W2. reflexivity. Qed.
Lemma phiONH2_eq P s : phiONH2 P s = lin3e1b_fastphi2.phiONW2 P s.
Proof. unfold lin3e1b_fastphi2.phiONW2. rewrite phiONH2_u, !blkY_W2. exact eq_refl. Qed.
Definition VplX (Pb : nat) : list rt := enc (dg (blkY Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat]).
Lemma VplX_eq Pb : VplX Pb = VplN Pb.
Proof. unfold VplX, VplN. rewrite blkY_W2, lin3c4_cchild.blkW2_fast. reflexivity. Qed.
Lemma usedX_eq F s k : usedWQH F s k = usedW F s k.
Proof. rewrite usedWQH_eq. apply lin3s5_vdesc.usedWQ_eq. Qed.
Lemma anaSH2_eq P s : anaSH2 P s = anaS P s.
Proof. unfold anaSH2, lin3s7_child.anaS. cbv zeta. rewrite !blkY_W2. exact eq_refl. Qed.
Definition jumpKX : fam -> N -> N -> N := jumpKY.
Lemma jumpKX_eq F s G : jumpKX F s G = jumpKW F s G.
Proof. exact (jumpKY_eq F s G). Qed.
(* ---------- canonical search, the two literal steps and the chain ---------- *)
Definition isCanonY (X : list rt) (T : tailT) : option (nat * N * list nat) :=
  match rt2dgA X 0 [] with
  | Some Dl =>
    match decodeY Dl T with
    | Some (FO P0 Tq, s0) =>
      if tail_eqb Tq T then if (s0 <=? 2 * lin3e0_fastphi.LpF P0)%N then
        let D := phiONH2 P0 s0 in if rts_eqb X (enc D) then Some (P0, s0, D) else None
      else None else None
    | _ => None
    end
  | None => None
  end.
Lemma isCanonY_eq X T : isCanonY X T = isCanonO2 X T.
Proof.
  unfold isCanonY, isCanonO2. destruct (rt2dgA X 0 []) as [Dl|]; [|reflexivity]. rewrite decodeY_eq. destruct (decodeW Dl T) as [[[P0 Tq|P0 Tq|P0|P0] s0]|]; try reflexivity.
  rewrite lin3e0_fastphi.LpF_eq, phiOY_eq. destruct (tail_eqb Tq T); reflexivity.
Qed.
Fixpoint canonStrideY (w fuel : nat) (X : list rt) (T : tailT) (k : nat) : option (nat * nat * N) :=
  match isCanonY X T with
  | Some (P0, s0, _) => Some (k, P0, s0)
  | None => match fuel with
            | O => None
            | S f => match iterC w X T with Some (Y, T', _) => canonStrideY w f Y T' (k + w) | None => None end
            end
  end.
Lemma canonStrideY_eq w fuel : forall X T k, canonStrideY w fuel X T k = canonStride w fuel X T k.
Proof.
  induction fuel as [|f IH]; intros X T k; cbn [canonStrideY canonStride]; rewrite isCanonY_eq; [reflexivity|].
  destruct (isCanonO2 X T) as [[[a b] D]|]; [reflexivity|]. destruct (iterC w X T) as [[[Y T'] u]|]; [apply IH|reflexivity].
Qed.
Definition canonHintY (w fc : nat) (X : list rt) (T : tailT) : option (nat * nat * N * list nat) :=
  match isCanonY X T with
  | Some (P2, s2, Dd) => Some (0%nat, P2, s2, Dd)
  | None => match canonStrideY w fc X T 0 with Some (k, P2, s2) => Some (k, P2, s2, phiONH2 P2 s2) | None => None end
  end.
Lemma canonHintY_eq w fc X T : canonHintY w fc X T = canonHint w fc X T.
Proof.
  unfold canonHintY, canonHint. rewrite isCanonY_eq, canonStrideY_eq. destruct (isCanonO2 X T) as [[[a b] D]|]; [reflexivity|].
  destruct (canonStride w fc X T 0) as [[[a b] c]|]; [rewrite phiOY_eq|]; reflexivity.
Qed.
Definition slowStepY (fu fc : nat) (P : nat) (s G H : N) :=
  let c0 := cellsO P s in
  match jumpHint2Y fu P s G c0 (-2)%Z with
  | None => None
  | Some (k1, Dk) =>
    let u := (3 * k1 + N.of_nat (cellsD Dk) - c0)%N in
    let gcN := (G - u)%N in let gc := N.to_nat gcN in
    if ((k1 <=? s) && (s <=? 2 * LpN P) && (u + gcN =? G))%N then
      let X := enc Dk ++ lin3c3_marker.dgt gc ++ [T0] in
      match canonHintY 16 fc X tE with
      | Some (k2, P2, s2, D2) =>
        match iterC k2 X tE with
        | Some (Y, tE, u) =>
          if rts_eqb Y (enc D2) then if (N.of_nat u <=? H)%N then if (s2 <=? 2 * LpN P2)%N
          then Some ((k1, gc, k2, P2, s2), (H - N.of_nat u)%N) else None else None else None
        | _ => None
        end
      | None => None
      end
    else None
  end.
Lemma slowStepY_eq fu fc P s G H : slowStepY fu fc P s G H = slowStep fu fc P s G H.
Proof.
  unfold slowStepY, slowStep. cbv zeta. rewrite cellsO_eq, phiOY_eq, jumpHint2Y_eq.
  destruct (jumpHint2 fu P s G _ (-2)%Z) as [[k1 Dk]|]; [|reflexivity]. unfold stepOK, usedD. rewrite N2Nat.id.
  destruct (_ && _ && _)%bool; [|reflexivity]. rewrite canonHintY_eq. destruct (canonHint 16 fc _ tE) as [[[[k2 P2] s2] D2]|]; [|reflexivity].
  destruct (iterC k2 _ tE) as [[[Y TT] u]|]; [|reflexivity]. destruct TT; try reflexivity. destruct (rts_eqb _ _); [|reflexivity]. destruct (_ <=? H)%N; reflexivity.
Qed.
Definition finalStepY (fu fc : nat) (P : nat) (s G : N) :=
  let c0 := cellsO P s in
  match jumpHint2Y fu P s G c0 (-2)%Z with
  | None => None
  | Some (k1, Dk) =>
    let u := (3 * k1 + N.of_nat (cellsD Dk) - c0)%N in
    let gcN := (G - u)%N in let gc := N.to_nat gcN in
    if ((k1 <=? s) && (s <=? 2 * LpN P) && (u + gcN =? G))%N then
      let X := enc Dk ++ lin3c3_marker.dgt gc ++ [T0; T1; T0] in
      match canonHintY 1 fc X t1 with
      | Some (kf, Pf, sf, Df) =>
        match iterC kf X t1 with
        | Some (Y, t1, u) => if rts_eqb Y (enc Df) then Some ((k1, gc, kf, Pf, sf), (Pf, sf, u)) else None
        | _ => None
        end
      | None => None
      end
    else None
  end.
Lemma finalStepY_eq fu fc P s G : finalStepY fu fc P s G = finalStep fu fc P s G.
Proof.
  unfold finalStepY, finalStep. cbv zeta. rewrite cellsO_eq, phiOY_eq, jumpHint2Y_eq.
  destruct (jumpHint2 fu P s G _ (-2)%Z) as [[k1 Dk]|]; [|reflexivity]. unfold stepOK, usedD. rewrite N2Nat.id.
  destruct (_ && _ && _)%bool; [|reflexivity]. rewrite canonHintY_eq. reflexivity.
Qed.
Fixpoint chainFY (fu fc : nat) (P : nat) (s G : N) (f : option fstate) (Hs : list N) (acc : N) {struct Hs} : option ((nat * N * nat) * N) :=
  match Hs with
  | H :: Hs' =>
    match lin3c4_cchild.fastOf8D P f G with
    | Some (k1, (LP2, xm, rho2, D2, b2)) => chainFY fu fc (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) Hs' (acc + 3 * k1)%N
    | None =>
      match slowStepY fu fc P s G H with
      | Some (st, G') => let '(_, _, _, P2, s2) := st in chainFY fu fc P2 s2 G' (anaSH2 P2 s2) Hs' (acc + stepIncN st)%N
      | None => None
      end
    end
  | [] => match finalStepY fu fc P s G with Some (fin, r) => Some (r, (acc + stepIncN fin)%N) | None => None end
  end.
Lemma chainFY_eq fu fc Hs : forall P s G f acc, chainFY fu fc P s G f Hs acc = lin3s9_child.chainF8A fu fc P s G f Hs acc.
Proof.
  induction Hs as [|H Hs IH]; intros P s G f acc; cbn [chainFY lin3s9_child.chainF8A].
  - rewrite finalStepY_eq. reflexivity.
  - rewrite lin3c4_cchild.fastOf8D_eq, slowStepY_eq. destruct (fastOf8 P f G) as [[k1 [[[[LP2 xm] rho2] D2] b2]]|]; [apply IH|].
    destruct (slowStep fu fc P s G H) as [[[[[[k1 gc] k2] P2] s2] G']|]; [|reflexivity]. rewrite anaSH2_eq. apply IH.
Qed.
Local Open Scope N_scope.
Definition trainJY (j P : nat) (G : N) (f : option fstate) : option (nat * N * N * fstate * N) :=
  match f with
  | Some (LP, xm, rho, Dv, b) =>
    if Nat.leb 1 j then if G =? gC (S j) then if LP =? lin3e0_fastphi.LpF P then if trainChkY P (3 * rho - Dv) Dv b (S j) j then
      let '(rho', Dv') := regStateF P rho Dv b (S j) j in
      let LP' := lin3e0_fastphi.LpF (P + j) in
      Some ((P + j)%nat, sOf xm LP' rho', gC (S j - j), (LP', xm, rho', Dv', pDp), gS2C (S j) j + Dv - Dv' - bD b)
    else None else None else None else None
  | None => None
  end.
Lemma trainJY_eq j P G f : trainJY j P G f = trainJ j P G f.
Proof.
  unfold trainJY, trainJ. destruct f as [[[[[LP xm] rho] Dv] b]|]; [|reflexivity]. rewrite trainChkY_eq.
  destruct (Nat.leb 1 j); [|reflexivity]. destruct (G =? _); [|reflexivity]. destruct (LP =? _); reflexivity.
Qed.
Fixpoint chainGY (fu fc tries j : nat) (P : nat) (s G : N) (f : option fstate) (acc : N) {struct j} : option ((nat * N * nat) * N) :=
  match j with
  | O => chainFY fu fc P s G f [6] acc
  | S j' =>
    let try := (Nat.ltb 0 tries && sizeOK j f)%bool in
    match (if try then trainJY j P G f else None) with
    | Some (P', s', G', f', inc) => chainFY fu fc P' s' G' (Some f') [6] (acc + inc)
    | None =>
      let t' := if try then Nat.pred tries else tries in
      let H := gC (S j') in
      match lin3c4_cchild.fastOf8D P f G with
      | Some (k1, (LP2, xm, rho2, D2, b2)) => chainGY fu fc t' j' (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) (acc + 3 * k1)
      | None =>
        match slowStepY fu fc P s G H with
        | Some (st, G') => let '(_, _, _, P2, s2) := st in chainGY fu fc t' j' P2 s2 G' (anaSH2 P2 s2) (acc + stepIncN st)
        | None => None
        end
      end
    end
  end.
Theorem chainGY_eq fu fc j : forall tries P s G f acc, FInv P s f ->
  chainGY fu fc tries j P s G f acc = lin3s9_child.chainF8A fu fc P s G f (lin3s9_child.gapsC j ++ [6]) acc.
Proof.
  intros tries P s G f acc. rewrite <- chainG_eq. revert tries P s G f acc.
  induction j as [|j' IH]; intros tries P s G f acc HF; [apply chainFY_eq|]. cbn [chainGY]. cbv zeta. rewrite trainJY_eq.
  destruct (if (Nat.ltb 0 tries && sizeOK (S j') f)%bool then trainJ (S j') P G f else None) as [[[[[P' s'] G'] f'] inc]|] eqn:EJ.
  - destruct (Nat.ltb 0 tries && sizeOK (S j') f)%bool; [|discriminate]. rewrite chainFY_eq. exact (trainJ_eq fu fc (S j') P s G f acc _ HF EJ).
  - rewrite lin3c4_cchild.fastOf8D_eq, slowStepY_eq. cbn [chainG].
    destruct (fastOf8 P f G) as [[k1 [[[[LP2 xm2] rho2] D2] b2]]|] eqn:Ef.
    + apply IH. destruct f as [[[[[LP xm] rho] Dv] b]|]; [|discriminate]. unfold fastOf8 in Ef.
      destruct (fastStep8 P rho Dv b G) as [[[k0 rho0] D0]|] eqn:E8; [|discriminate]. injection Ef as <- <- <- <- <- <-. destruct HF as (-> & _ & HI).
      destruct (fastStep8_ok P xm rho Dv b G 0 k0 rho0 D0 HI E8) as [_ HI2]. split; [reflexivity|]. split; [reflexivity|exact HI2].
    + destruct (slowStep fu fc P s G (gC (S j'))) as [[[[[[a1 a2] a3] P2] s2] G2]|]; [|reflexivity]. rewrite anaSH2_eq. apply IH, anaS_ok.
Qed.
Local Close Scope N_scope.
Definition genHeadX (fs : nat) (P : nat) (rho gbc : N) : option (N * nat * nat * nat * N) :=
  let F := FE (S P) tE in
  let k1 := jumpKX F rho gbc in
  let gcN := (gbc - usedWQH F rho k1)%N in
  if (gcN <=? 3)%N then
  let gc := N.to_nat gcN in
  match enc (phiENX (S P) (rho - k1)) with
  | Tp :: T1 :: W =>
    match lin3s_frame.psweep [3] W with
    | Some (2 :: s :: K) =>
      match canonStrideY 16 fs (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE 0 with
      | Some (kr, P0, s0) => Some (k1, gc, kr, P0, s0)
      | None => None
      end
    | _ => None
    end
  | _ => None
  end
  else None.
Lemma genHeadX_eq fs P rho gbc : genHeadX fs P rho gbc = genHead fs P rho gbc.
Proof. unfold genHeadX, genHead. cbv zeta. rewrite jumpKX_eq, usedX_eq, phiENX_eq, lin3c4_cchild.phiENW2_phiEN.
  destruct (_ <=? 3)%N; [|reflexivity]. destruct (enc _) as [|[| |] [|[| |] W]]; try reflexivity.
  destruct (lin3s_frame.psweep [3] W) as [[|[|[|[|z]]] [|s K]]|]; try reflexivity. rewrite canonStrideY_eq. reflexivity. Qed.
Definition childChkHeadX (P : nat) (rho gbc : N) (hd : N * nat * nat * nat * N) : option (N * nat) :=
  let '(k1, gc, kr, P0, s0) := hd in
  if (Nat.leb 2 P && (k1 <=? rho)%N && (rho <=? LpN (S P) - 1)%N && Nat.leb gc 3 &&
      (usedWQH (FE (S P) tE) rho k1 + N.of_nat gc =? gbc)%N)%bool then
  match lin3c2_coll.dsweep (VplX (S P)) tE with
  | Some (Yd, tE, c) =>
    if rts_eqb Yd (enc (phiONH2 P (2 * lin3e0_fastphi.LpF P - 2))) then
    match enc (phiENX (S P) (rho - k1)) with
    | Tp :: T1 :: W =>
      match lin3s_frame.psweep [3] W with
      | Some (2 :: s :: K) =>
        if forallb (Nat.leb 2) (s :: K) then
        match iterC kr (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE with
        | Some (Y, tE, ur) =>
          if (rts_eqb Y (enc (phiONH2 P0 s0)) && (N.of_nat ur <=? 6 * LpN P)%N)%bool then
            Some ((6 * LpN P - N.of_nat ur)%N, c)
          else None
        | _ => None
        end
        else None
      | _ => None
      end
    | _ => None
    end
    else None
  | _ => None
  end
  else None.
Lemma childChkHeadX_eq P rho gbc hd : childChkHeadX P rho gbc hd = childChkHead P rho gbc hd.
Proof.
  unfold childChkHeadX, childChkHead. destruct hd as [[[[k1 gc] kr] P0] s0].
  rewrite usedX_eq, lin3s4_traing.usedW_eq, VplX_eq, phiENX_eq, lin3c4_cchild.phiENW2_phiEN, !phiONH2_eq, (lin3c1_cfast2.phiONW2_phiON P0 s0). reflexivity.
Qed.
Local Open Scope N_scope.
Definition childRunX (tries fs fu fc : nat) (P : nat) (rho gbc : N) : option (nat * N * nat * N * nat) :=
  match genHeadX fs P rho gbc with
  | Some (k1, gc, kr, P0, s0) =>
    match childChkHeadX P rho gbc (k1, gc, kr, P0, s0) with
    | Some (G0, c) =>
      match chainGY fu fc tries (P - 1) P0 s0 G0 (anaSH2 P0 s0) 0 with
      | Some ((P', s', uf), i) => Some (P', s', uf, (i + 3 * N.of_nat kr + 3 + 3 * k1)%N, c)
      | None => None
      end
    | None => None
    end
  | None => None
  end.
Lemma childRunX_eq tries fs fu fc P rho gbc : childRunX tries fs fu fc P rho gbc = lin3s9_child.childRun9 fs fu fc P rho gbc.
Proof.
  unfold childRunX, lin3s9_child.childRun9. rewrite genHeadX_eq. destruct (genHead fs P rho gbc) as [[[[[k1 gc] kr] P0] s0]|]; [|reflexivity].
  rewrite childChkHeadX_eq. destruct (childChkHead P rho gbc _) as [[G0 c]|]; [|reflexivity].
  rewrite anaSH2_eq, chainGY_eq by apply anaS_ok. reflexivity.
Qed.
Local Close Scope N_scope.

Definition WOvX (Pb : nat) : list Sym := [S1;S1;S1;S1;S1;S1;S1] ++ flat (enc (dg (blkY Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat])).
Lemma WOvX_eq Pb : WOvX Pb = WOvC Pb.
Proof. unfold WOvX, WOvC. rewrite blkY_W2, lin3s10_phi.blkS_eq. reflexivity. Qed.
Definition WOvR (Pb : nat) : list run :=
  match goD (dg (blkY Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat]) [] with (S1, k) :: r => (S1, (k + 7)%N) :: r | r => (S1, 7%N) :: r end.
Lemma WOvR_eq Pb : WOvR Pb = rle_cells (WOvC Pb).
Proof.
  rewrite <- WOvX_eq. unfold WOvR, WOvX. rewrite <- (app_nil_r (flat (enc _))). change (@nil run) with (rle_cells []). rewrite goD_eq.
  change (@nil run) with (rle_cells []).
  cbn [app rle_cells]. destruct (rle_cells _) as [|[[] k] r]; [reflexivity|reflexivity|]. cbn [pushc sym_eqb]. do 2 f_equal; try lia.
Qed.
Definition childGY (v : lmv) : bool :=
  match vR v with
  | [] => false
  | _ :: R1 => match vdec v with
               | Some (FE Pb _, _) => let W := WOvR Pb in if rlen (length W + 2) R1 then true else lin3s14_rmac2.stripMis W R1
               | _ => true
               end
  end.
Lemma childGY_eq v : childGY v = lin3s14_rmac2.childG v.
Proof. unfold childGY, lin3s14_rmac2.childG. destruct (vR v); [reflexivity|]. destruct (vdec v) as [[[]]|]; try reflexivity. cbv zeta. rewrite WOvR_eq. reflexivity. Qed.
Definition try_childX (tries fs fu fc : nat) (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vdec v with
  | Some (FE Pb T', rho) =>
    if (tail_eqb (vT v) tE && tail_eqb T' tE && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FE Pb T') rho)) &&
        (3 <=? Pb)%nat)%bool then
    match vR v with
    | (S0, gbc) :: R1 =>
      match strip (WOvR Pb) R1 with
      | Some ((S0, Gr) :: Rt) =>
        match childRunX tries fs fu fc (Pb - 1) rho gbc with
        | Some (P', s', uf, inc, cE) =>
          let U := (lin3s9_uo.UoQ (Pb - 1) + lin3s6_kd.KdC (Pb - 1) + Z.of_nat uf)%Z in
          if (Z.leb 0 U && Z.leb (Z.of_nat cE + U) (Z.of_N Gr))%bool then
            Some (outY (vL0 v) (inc + vn v) (phiONH2 P' s') t1
                    (pushn S0 (Z.to_N (Z.of_N Gr - Z.of_nat cE - U)) Rt), 0%N)
          else None
        | None => None
        end
      | _ => None
      end
    | _ => None
    end
    else None
  | _ => None
  end.
Lemma try_childX_eq tries fs fu fc v c : try_childX tries fs fu fc v c = try_child10F_v fs fu fc v c.
Proof.
  unfold try_childX, try_child10F_v.
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try reflexivity.
  destruct (_ && _ && _ && _)%bool; [|reflexivity].
  destruct (vR v) as [|[[] gbc] R1]; try reflexivity.
  rewrite WOvR_eq. destruct (strip (rle_cells (WOvC Pb)) R1) as [[|[[] Gr] Rt]|]; try reflexivity.
  rewrite childRunX_eq. destruct (lin3s9_child.childRun9 fs fu fc (Pb - 1) rho gbc) as [[[[[P' s'] uf] inc] cE]|]; [|reflexivity].
  rewrite outY_eq, phiONH2_eq, lin3s10_phi.phiONC_eq. reflexivity.
Qed.
End lin3z09_child.

Module lin3z09_crossy.
(* Cross (index 1000000 + k) with the one-pass landing test lin3z09_land.landY and all constants of a move computed once.   crossMoveY_sound : crossMoveY x = Some (y, k) -> sdenL x -[tm]->* sdenL y. *)
Import lin3r_rules lin3r_round lin3t_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim lin3e0_sim7 lin3s4_sim
 lin3r2_halt lin3r6_sym lin3r8_sym lin3r8_abs lin3r8_cont lin3r8_tab lin3s3_ret lin3s3_fdesc lin3r15_cont lin3r16_win lin3r19_jump lin3r20_round
 lin3r20_jumpc lin3r20_mtab lin3s7_blk lin3s7_cells lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e15_psi lin3e15_ucls lin3e15_cross
 lin3e15_inst lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_ltape lin3e11_left lin3s17_cross lin3s17_fast lin3c7_cross lin3z09_blkw lin3z09_reg
 lin3z09_cross lin3z09_land lin3z09_h2 lin3z09_kern.
Set Warnings "-abstract-large-number".
Local Open Scope N_scope.
Record cK := mkCK { kA : Z; kK : Z; kW : Z; kL1 : Z; kL0 : Z; kS1t : N; kS1f : N; kS0t : N; kS0f : N; kSc : N }.
Definition mkK (P : nat) (A K : Z) : cK :=
  mkCK A K (4 ^ Z.of_nat (S P))%Z (2 * Z.of_nat (S P))%Z (2 * Z.of_nat P)%Z
    (offR (FO (S P) t1) (regN true)) (offR (FO (S P) t1) (regN false)) (offR (FO P t1) (regN true)) (offR (FO P t1) (regN false)) (scN P).
Definition idY (E : Z) (c L : _) : N := dv3 (Z.to_N (E + Z.of_N c + L)).
Lemma idY_eq E c L : idY E c L = Z.to_N (E + Z.of_N c + L) / 3.
Proof. apply dv3_eq. Qed.
Definition s1Y (k : cK) (c : ucl) (Yh : Z) (cu : N) (hb : bool) : N :=
  idY (4 * Yh + uAl c) (cu + cellsW (uvo c)) (kL1 k) + (if hb then kS1t k else kS1f k).
Definition n1Y (k : cK) (c : ucl) (Yh : Z) (cu : N) (hb : bool) : N :=
  3 * (kSc k - (idY Yh (cu + cellsW (uvi c)) (kL0 k) + (if hb then kS0t k else kS0f k))) + 2 + udc c.
Definition YhY (k : cK) (Y0 : Z) (hb : bool) : Z := if hb then (Y0 - kW k)%Z else Y0.
Lemma YhY_ok P A K r hb : YhY (mkK P A K) (A - 4 * Z.of_N (r / 4))%Z hb = YhOf A P r hb.
Proof. unfold YhY, YhOf, mkK. cbn [kW]. destruct hb; [reflexivity|]. rewrite Z.sub_0_r. reflexivity. Qed.
Lemma K_s1 P r c cu hb A K : s1Y (mkK P A K) c (YhY (mkK P A K) (A - 4 * Z.of_N (r / 4))%Z hb) cu hb = exSf c P (YhOf A P r hb) cu hb.
Proof. rewrite YhY_ok. unfold s1Y, exSf, stOf. rewrite idY_eq. unfold idxF, mkK. cbn [kL1 kS1t kS1f]. destruct hb; reflexivity. Qed.
Lemma K_n1 P r c cu hb A K : n1Y (mkK P A K) c (YhY (mkK P A K) (A - 4 * Z.of_N (r / 4))%Z hb) cu hb = exNf c P (YhOf A P r hb) cu hb.
Proof. rewrite YhY_ok. unfold n1Y, exNf, stOf. rewrite idY_eq. unfold idxF, mkK. cbn [kL0 kS0t kS0f kSc]. destruct hb; reflexivity. Qed.

Fixpoint firstLandY (M : N) (ys : list cY) (Y0 : Z) (rm r : N) : option (ucl * N * bool) :=
  match ys with
  | [] => None
  | y :: ys' => match landY M y Y0 rm r with Some (cu, hb) => Some (cC y, cu, hb) | None => firstLandY M ys' Y0 rm r end
  end.
Lemma land34 r : N.land r 3 = r mod 4.
Proof. change 3 with (N.ones 2). rewrite N.land_ones. reflexivity. Qed.
Lemma shr4 r : N.shiftr r 2 = r / 4.
Proof. rewrite N.shiftr_div_pow2. reflexivity. Qed.
Lemma firstLandY_ok P r : forall cs, forallb (fun c => Nat.leb (length (uvi c)) P && Nat.eqb (length (uvo c)) (S (length (uvi c)))) cs = true ->
  forall c cu hb, firstLandY (N.of_nat P + 8) (map (mkY (N.of_nat P + 8) P) cs) (AP P - 4 * Z.of_N (N.shiftr r 2))%Z (N.land r 3) r = Some (c, cu, hb) ->
  In c cs /\ exists u, LandW c P r u hb /\ cu = cellsW u.
Proof.
  rewrite land34, shr4. induction cs as [|c0 cs IH]; intros Hl c cu hb H; cbn [map firstLandY] in H; [discriminate|].
  cbn [forallb] in Hl. apply andb_prop in Hl as [H0 Hl]. apply andb_prop in H0 as [H1 H2]. apply Nat.leb_le in H1. apply Nat.eqb_eq in H2.
  destruct (landY _ (mkY _ P c0) _ _ r) as [[cu0 hb0]|] eqn:E.
  - injection H as <- <- <-. destruct (landY_ok (N.of_nat P + 8) P c0 _ r _ _ H1 H2 ltac:(lia) E) as (u & E1 & E2).
    split; [left; reflexivity|]. exists u. split; [exact (landW_ok _ _ _ _ _ (landZ_imp _ _ _ _ _ E1))|exact E2].
  - destruct (IH Hl _ _ _ H) as [I1 I2]. split; [right; exact I1|exact I2].
Qed.

Fixpoint crossRY (M : N) (ys : list cY) (k : cK) (R L : list run) (s n G r : N) {struct R} : crossRes :=
  match R with
  | (S1, m) :: (S0, G2) :: R' =>
    if (m =? 6) && (4096 <=? G2) then
      let Y0 := (kA k - 4 * Z.of_N (N.shiftr r 2))%Z in
      match firstLandY M ys Y0 (N.land r 3) r with
      | Some (c, cu, hb) =>
        let Yh := YhY k Y0 hb in
        let s1 := s1Y k c Yh cu hb in let n1 := n1Y k c Yh cu hb in
        let L1 := stackN [2; 6 + 3 * s + n] ++ L in
        let rn := (Z.of_N G2 - 4 + 4 * Z.of_N r - kK k)%Z in
        if (0 <=? rn)%Z then
          let '(k0, L', s', n', G', R'') := crossRY M ys k R' L1 s1 n1 (G2 - ue c) (Z.to_N rn) in
          (S k0, L', s', n', G', R'')
        else (1%nat, L1, s1, n1, G2 - ue c, R')
      | None => (O, L, s, n, G, R)
      end
    else (O, L, s, n, G, R)
  | _ => (O, L, s, n, G, R)
  end.

Theorem crossRY_sound cs P : clsOK cs -> forallb (fun c => Nat.leb (length (uvi c)) P && Nat.eqb (length (uvo c)) (S (length (uvi c)))) cs = true -> (1 <= P)%nat -> forall R L s n G r k L' s' n' G' R'',
  s <= 2 * LpN (S P) -> (Z.of_N G - Z.of_N (bOf (S P) s) = Z.of_N r)%Z ->
  crossRY (N.of_nat P + 8) (map (mkY (N.of_nat P + 8) P) cs) (mkK P (AP P) (KR P)) R L s n G r = (k, L', s', n', G', R'') ->
  s' <= 2 * LpN (S P) /\
  forall zl zr,
    cfgR (den L zl) (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> den R zr) -[tm]->*
    cfgR (den L' zl) (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat G') *> den R'' zr).
Proof.
  intros Hcs Hlen HP.
  assert (Stop : forall R L s n G k L' s' n' G' R'', s <= 2 * LpN (S P) ->
            (O, L, s, n, G, R) = (k, L', s', n', G', R'') ->
            s' <= 2 * LpN (S P) /\ forall zl zr,
              cfgR (den L zl) (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> den R zr) -[tm]->*
              cfgR (den L' zl) (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat G') *> den R'' zr)).
  { intros R L s n G k L' s' n' G' R'' Hs E. injection E as <- <- <- <- <- <-. split; [exact Hs|].
    intros zl zr. apply evstep_refl. }
  fix IH 1. intros R L s n G r k L' s' n' G' R'' Hs Hr.
  destruct R as [|[b1 m] R1]; [apply Stop; exact Hs|].
  destruct b1; [apply Stop; exact Hs|].
  destruct R1 as [|[b2 G2] R']; [apply Stop; exact Hs|].
  destruct b2; [|apply Stop; exact Hs].
  cbn [crossRY kA kK].
  destruct ((m =? 6) && (4096 <=? G2)) eqn:Eb; [|apply Stop; exact Hs].
  apply andb_prop in Eb as [Em HG2]. apply N.eqb_eq in Em. subst m. apply N.leb_le in HG2.
  cbv zeta.
  destruct (firstLandY _ (map (mkY (N.of_nat P + 8) P) cs) _ (N.land r 3) r) as [[[c cu] hb]|] eqn:EL; [|apply Stop; exact Hs].
  destruct (firstLandY_ok P r cs Hlen _ _ _ EL) as (Hin & u & HL & Ecu).
  destruct (Hcs c Hin) as (Hok & Hue & Hrun).
  assert (Hb : bOf (S P) s <= G) by lia.
  assert (Er : G - bOf (S P) s = r) by lia.
  rewrite <- Er in HL.
  assert (U := fun l0 rr => eG_unit_w c Hok Hrun P HP s n G G2 l0 rr u hb Hs Hb HL HG2).
  cbv zeta in U. rewrite Er in U, HL.
  destruct (exit_fast c P r u hb Hok HL) as [ES EN]. rewrite ES, EN in U.
  change (kA (mkK P (AP P) (KR P))) with (AP P). change (kK (mkK P (AP P) (KR P))) with (KR P). rewrite shr4.
  rewrite (K_s1 P r c cu hb), (K_n1 P r c cu hb), Ecu by reflexivity.
  set (s1 := exSf c P (YhOf (AP P) P r hb) (cellsW u) hb) in *.
  set (n1 := exNf c P (YhOf (AP P) P r hb) (cellsW u) hb) in *.
  destruct (U 0inf 0inf) as (Hs1 & _ & _ & HR & _).
  assert (Run1 : forall zl zr,
    cfgR (den L zl) (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> den ((S1, 6) :: (S0, G2) :: R') zr) -[tm]->*
    cfgR (den (stackN [2; 6 + 3 * s + n] ++ L) zl) (N.to_nat n1) (enc (phiO (S P) (N.to_nat s1)))
         (tc t1 *> [S0]^^(N.to_nat (G2 - ue c)) *> den R' zr)).
  { intros zl zr. destruct (U (den L zl) (den R' zr)) as (_ & _ & _ & _ & Run1).
    rewrite stackN_den. cbn [map den].
    replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n)%nat by lia.
    exact Run1. }
  destruct (Z.leb_spec 0 (Z.of_N G2 - 4 + 4 * Z.of_N r - KR P)) as [Hrn|Hrn].
  - destruct (crossRY (N.of_nat P + 8) (map (mkY (N.of_nat P + 8) P) cs) (mkK P (AP P) (KR P)) R' (stackN [2; 6 + 3 * s + n] ++ L) s1 n1 (G2 - ue c)
               (Z.to_N (Z.of_N G2 - 4 + 4 * Z.of_N r - KR P))) as [[[[[k1 L1] s2] n2] G1] R1] eqn:ER.
    intro E. injection E as <- <- <- <- <- <-.
    assert (Hinv : (Z.of_N (G2 - ue c) - Z.of_N (bOf (S P) s1) = Z.of_N (Z.to_N (Z.of_N G2 - 4 + 4 * Z.of_N r - KR P)))%Z) by lia.
    destruct (IH R' _ _ _ _ _ _ _ _ _ _ _ Hs1 Hinv ER) as (Hs' & Run2).
    split; [exact Hs'|]. intros zl zr. eapply evstep_trans; [apply Run1|apply Run2].
  - intro E. injection E as <- <- <- <- <- <-. split; [exact Hs1|]. exact Run1.
Qed.

(* ---------- the arrival register and the first budget ---------- *)
Definition canonArrY (x : lscfg) : option (nat * N * N * N * list run * list run * list titem) :=
  match x with
  | ((c, Z), []) =>
    match mklmvSW2 c with
    | Some v =>
      match vdec v, vR v with
      | Some (FO q t1, s), (S0, G) :: Rt =>
        if tail_eqb (vT v) t1 then if list_nat_eqb (vDg v) (fst (phiFNH2 (FO q t1) s))
        then Some (q, s, vn v, G, vL0 v, Rt, Z) else None else None
      | _, _ => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma canonArrY_eq x : canonArrY x = canonArrS x.
Proof.
  unfold canonArrY, canonArrS. destruct x as [[c Z] [|z ZL]]; [|reflexivity]. rewrite mklmvSW2_eq. destruct (mklmvS c) as [v|]; [|reflexivity].
  destruct (vdec v) as [[[q T|q T|q|q] s]|]; try reflexivity. destruct T; try reflexivity. destruct (vR v) as [|[[] G] Rt]; try reflexivity.
  rewrite phiFNH2_eq. destruct (tail_eqb (vT v) t1); reflexivity.
Qed.
Definition endY (q : nat) (T : tailT) : nat :=
  cdiff (enc (phiONH2 q 0)) T (enc (1 :: 0 :: dg (blkY q (lin3e0_fastphi.LpF q - 1)) ++ [0])%nat) T.
Definition cQY (q : nat) : nat :=
  match roundT (enc (phiONH2 (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1))) t1 with Some (_, _, c) => c | None => 0%nat end.
Definition bOfY (q : nat) (s : N) : N := usedWQY (FO q t1) s s + N.of_nat (endY q t1) + N.of_nat (cQY q).
Lemma phiOF_Y q s : phiONH2 q s = lin3e1b_fastphi2.phiONW2 q s.
Proof. exact (lin3z09_kern.phiOY_eq q s). Qed.
Lemma bOfY_eq q s : bOfY q s = bOf q s.
Proof.
  rewrite <- bOfF_eq. unfold bOfY, bOfF, cQY, cQ, endY, lin3c1_cfdesc.usedEndF4, phiOF.
  rewrite usedWQY_eq, lin3s5_vdesc.usedWQ_eq, lin3s4_traing.usedW_eq, lin3s10_core.usedFNC_eq, !phiOF_Y, blkY_W2. reflexivity.
Qed.
Definition lenOK (P : nat) : bool := forallb (fun c => Nat.leb (length (uvi c)) P && Nat.eqb (length (uvo c)) (S (length (uvi c)))) allcls.
Definition outCfgY (P : nat) (L : list run) (s n G : N) (R : list run) (Z : list titem) : lscfg :=
  ((outY L n (phiONH2 (S P) s) t1 ((S0, G) :: R), Z), []).
Lemma outCfgY_eq P L s n G R Z : outCfgY P L s n G R Z = outCfg P L s n G R Z.
Proof. unfold outCfgY, outCfg. rewrite outY_eq, phiOF_Y. reflexivity. Qed.
Definition crossMoveY (x : lscfg) : option (lscfg * nat) :=
  match canonArrY x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P)%nat && hasMarker Rt && lenOK P && (s <=? 2 * LpN (S P)))%bool then
      let b := bOfY (S P) s in
      if b <=? G then
        let '(k, L', s', n', G', R'') := crossRY (N.of_nat P + 8) (map (mkY (N.of_nat P + 8) P) allcls) (mkK P (APz P) (KUz P)) Rt L0 s n G (G - b) in
        match k with O => None | S _ => Some (outCfgY P L' s' n' G' R'' Z, k) end
      else None
    else None
  | _ => None
  end.

Theorem crossMoveY_sound x y k : crossMoveY x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof.
  unfold crossMoveY. rewrite canonArrY_eq. destruct (canonArrS x) as [[[[[[[q s] n] G] L0] Rt] Z]|] eqn:EA; [|discriminate].
  destruct q as [|P]; [discriminate|].
  destruct ((1 <=? P)%nat && hasMarker Rt && lenOK P && (s <=? 2 * LpN (S P)))%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb Hs]. apply andb_prop in Eb as [Eb Hlen]. apply andb_prop in Eb as [HP _].
  apply Nat.leb_le in HP. apply N.leb_le in Hs. cbv zeta.
  rewrite bOfY_eq, (APz_eq P HP), (KUz_eq P HP).
  destruct (N.leb_spec (bOf (S P) s) G) as [Hb|]; [|discriminate].
  destruct (crossRY (N.of_nat P + 8) (map (mkY (N.of_nat P + 8) P) allcls) (mkK P (AP P) (KR P)) Rt L0 s n G (G - bOf (S P) s)) as [[[[[k1 L1] s1] n1] G1] R1] eqn:ER.
  destruct k1 as [|k1]; [discriminate|]. intro H. injection H as <- <-.
  assert (Hinv : (Z.of_N G - Z.of_N (bOf (S P) s) = Z.of_N (G - bOf (S P) s))%Z) by lia.
  destruct (crossRY_sound allcls P allcls_ok Hlen HP _ _ _ _ _ _ _ _ _ _ _ _ Hs Hinv ER) as (_ & Run).
  rewrite (canonArrS_den _ _ _ _ _ _ _ _ EA), outCfgY_eq, outCfg_den. apply Run.
Qed.
End lin3z09_crossy.

Module lin3z09_fd.
(* the fresh descent (lin3e47_fast.freshDN, up to 31,381 levels, three words of the level's block each) with one short word a level.   At level q with block p the three words are those of LpN p - (m+1), LpN p - (m+3), LpN p - (m+1),
   m = q - p, so the second is the first one of two levels before.
     freshDY = lin3e47_fast.freshDN,   try_fdescY = lin3s14_fdesc.try_fdescS *)
(* cells of the word and "no B+ in it" in one pass; ls = the values LpN i below, highest first *)
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3e0_sim7 lin3s10_lm lin3t_round lin3k_phi
 lin3b2_fast lin3s13_fdacc lin3s14_fdesc lin3s14_ffast lin3e47_fast lin3z09_reg lin3z09_kern.
Local Open Scope N_scope.
Fixpoint ceL (ls : list N) (rho c : N) (e : bool) : N * bool :=
  match ls with
  | [] => (c, e)
  | l :: ls' =>
    if rho =? 0 then ceL ls' (l - 1) (c + 2) e
    else if rho <=? l then ceL ls' (rho - 1) (c + 1) e
    else if rho <=? 2 * l then ceL ls' (rho - l - 1) c e
    else if rho =? 2 * l + 1 then ceL ls' (l - 1) (c + 3) false
    else if rho <=? 3 * l + 1 then ceL ls' (rho - 2 * l - 2) (c + 2) e
    else ceL ls' (rho - 3 * l - 2) (c + 1) e
  end.
Fixpoint lps (p : nat) : list N := match p with O => [] | S p' => LpN p' :: lps p' end.
Fixpoint noBp (w : list ps) : bool := match w with [] => true | pBp :: _ => false | _ :: v => noBp v end.
Lemma rnd_noBp w b : snd (rndc b w) = noBp w.
Proof. induction w as [|x w IH]; [reflexivity|]. destruct x; cbn [rndc noBp]; try reflexivity; destruct (rndc b w) as [[w' c] e]; exact IH. Qed.
Lemma ceL_ok p : forall rho c e, ceL (lps p) rho c e = (c + lin3s7_blk.cellsW (blkN p rho), if noBp (blkN p rho) then e else false).
Proof.
  induction p as [|p IH]; intros rho c e; cbn [lps ceL blkN]; [cbn; f_equal; lia|]. cbv zeta.
  repeat match goal with |- context [if ?b then ceL _ _ _ _ else _] => destruct b end; rewrite IH; cbn [lin3s7_blk.cellsW lin3s7_blk.ccl noBp]; f_equal; try lia.
  destruct (noBp _); reflexivity.
Qed.
Definition cR (p : nat) (r : N) : N := lin3s7_blk.cellsW (blkN p (LpN p - r)).
Lemma ceL_cR p r : ceL (lps p) (LpN p - r) 0 true = (cR p r, snd (rnd (blkN p (LpN p - r)))).
Proof. rewrite ceL_ok. unfold cR, rnd. rewrite rnd_noBp, N.add_0_l. destruct (noBp _); reflexivity. Qed.

(* the block of the level before, with its numbers *)
Inductive blk0 := B0 (p : nat) (pN : N) (ls : list N) (Lp A0 A1 : N).
Definition mkB (p : nat) : blk0 := B0 p (N.of_nat p) (lps p) (LpN p) (LpN p + N.of_nat p) (match p with S (S p') => LpN (S p') + N.of_nat (S p') | _ => 0 end).
Lemma LpN_mono i : forall j, (i <= j)%nat -> LpN i <= LpN j.
Proof. induction j as [|j IH]; intro H; [replace i with 0%nat by lia; lia|]. destruct (Nat.eq_dec i (S j)) as [->|]; [lia|]. specialize (IH ltac:(lia)). cbn [LpN]. lia. Qed.
Lemma findpN_hit q p0 : (p0 < q)%nat -> 3 + N.of_nat q <= LpN p0 + N.of_nat p0 -> LpN (p0 - 1) + N.of_nat (p0 - 1) < 3 + N.of_nat q ->
  forall fuel p, (p <= p0)%nat -> (p0 - p < fuel)%nat -> findpN fuel p q (N.of_nat q) = Some p0.
Proof.
  intros H1 H2 H3. induction fuel as [|f IH]; intros p Hp Hf; [lia|]. cbn [findpN].
  destruct (Nat.ltb_spec p q); [|lia]. destruct (N.leb_spec (3 + (N.of_nat q - N.of_nat p)) (LpN p)) as [L|L].
  - destruct (Nat.eq_dec p p0) as [->|N0]; [reflexivity|]. exfalso. pose proof (LpN_mono p (p0 - 1) ltac:(lia)). lia.
  - destruct (Nat.eq_dec p p0) as [->|N0]; [lia|]. apply IH; lia.
Qed.
Definition hitB (t : blk0) (qN : N) : bool :=
  match t with B0 p pN ls Lp A0 A1 => if pN <? qN then if 3 + qN <=? A0 then if A1 <? 3 + qN then Nat.ltb p 64 else false else false else false end.
Lemma hitB_ok p q : (1 <= p)%nat -> hitB (mkB p) (N.of_nat q) = true -> findpN 64 1 q (N.of_nat q) = Some p.
Proof.
  intros Hp H. unfold hitB, mkB in H.
  destruct (N.ltb_spec (N.of_nat p) (N.of_nat q)); [|discriminate]. destruct (N.leb_spec (3 + N.of_nat q) (LpN p + N.of_nat p)); [|discriminate].
  destruct (_ <? _) eqn:E in H; [|discriminate]. apply N.ltb_lt in E. apply Nat.ltb_lt in H.
  apply findpN_hit; try lia. destruct p as [|[|p]]; [lia|cbn [Nat.sub LpN]; lia|]. replace (S (S p) - 1)%nat with (S p) by lia. exact E.
Qed.
Lemma findpN_ge fuel : forall p q qN r, findpN fuel p q qN = Some r -> (p <= r < q)%nat.
Proof.
  induction fuel as [|f IH]; intros p q qN r H; [discriminate|]. cbn [findpN] in H. destruct (Nat.ltb_spec p q); [|discriminate].
  destruct (_ <=? _); [injection H as <-; lia|]. apply IH in H. lia.
Qed.
Definition lvlY (t : blk0) (b qN : N) : N * option Z :=
  match t with B0 p pN ls Lp _ _ =>
    let m := qN - pN in
    let '(c, e) := ceL ls (Lp - (1 + m)) 0 true in
    (c, if N.log2 (m + b + 6) <? 2 * qN + 3 then Some (Z.of_N c - Z.of_N b + (if e then 4 else 0) - 6)%Z else None)
  end.
Definition missB (t : blk0) (r : N) : N := match t with B0 p _ ls Lp _ _ => fst (ceL ls (Lp - r) 0 true) end.
Definition pNB (t : blk0) : N := match t with B0 _ pN _ _ _ _ => pN end.
Fixpoint freshDY (fuel q : nat) (qN : N) (t : blk0) (a b : N) (acc : Z) : option Z :=
  if Nat.ltb q 2 then Some acc else
  match fuel with
  | O => None
  | S f =>
    if hitB t qN then
      let '(c, d) := lvlY t b qN in
      match d with Some d => freshDY f (Nat.pred q) (N.pred qN) t c a (acc + d) | None => None end
    else
      match findpN 64 1 q qN with
      | Some p =>
        let t' := mkB p in
        let m := qN - pNB t' in
        let '(c, d) := lvlY t' (missB t' (3 + m)) qN in
        match d with Some d => freshDY f (Nat.pred q) (N.pred qN) t' c (missB t' (2 + m)) (acc + d) | None => None end
      | None => None
      end
  end.
Lemma lvlY_ok p q : findpN 64 1 q (N.of_nat q) = Some p ->
  lvlY (mkB p) (cR p (3 + (N.of_nat q - N.of_nat p))) (N.of_nat q) = (cR p (1 + (N.of_nat q - N.of_nat p)), lvlDN q (N.of_nat q)).
Proof.
  intro F. pose proof (findpN_ge _ _ _ _ _ F) as R. unfold lvlY, mkB. rewrite ceL_cR. unfold lvlDN. rewrite F. unfold dBN, fbAN, fbBN, fbCN.
  replace (2 + (N.of_nat q - N.of_nat p - 1)) with (1 + (N.of_nat q - N.of_nat p)) by lia.
  fold (cR p (3 + (N.of_nat q - N.of_nat p))). fold (cR p (1 + (N.of_nat q - N.of_nat p))). f_equal.
  destruct (_ <? _); [|reflexivity]. f_equal. destruct (snd (rnd _)); lia.
Qed.
Lemma missB_ok p r : missB (mkB p) r = cR p r.
Proof. unfold missB, mkB. rewrite ceL_cR. reflexivity. Qed.
Lemma freshDY_ok fuel : forall q p a b acc, (1 <= p)%nat ->
  ((p < q)%nat -> a = cR p (2 + (N.of_nat q - N.of_nat p)) /\ b = cR p (3 + (N.of_nat q - N.of_nat p))) ->
  freshDY fuel q (N.of_nat q) (mkB p) a b acc = match freshDN fuel q (N.of_nat q) with Some z => Some (acc + z)%Z | None => None end.
Proof.
  induction fuel as [|f IH]; intros q p a b acc Hp I; cbn [freshDY freshDN]; destruct (Nat.ltb_spec q 2) as [Hq|Hq]; try reflexivity; try (f_equal; lia).
  assert (St : forall p', findpN 64 1 q (N.of_nat q) = Some p' -> (match lvlDN q (N.of_nat q) with
      | Some d => freshDY f (Nat.pred q) (N.pred (N.of_nat q)) (mkB p') (cR p' (1 + (N.of_nat q - N.of_nat p'))) (cR p' (2 + (N.of_nat q - N.of_nat p'))) (acc + d)
      | None => None end) = match (match lvlDN q (N.of_nat q), freshDN f (q - 1) (N.of_nat q - 1) with Some d, Some Dz => Some (d + Dz)%Z | _, _ => None end) with
         Some z => Some (acc + z)%Z | None => None end).
  { intros p' F. pose proof (findpN_ge _ _ _ _ _ F) as R. destruct (lvlDN _ _) as [d|]; [|reflexivity].
    replace (N.pred (N.of_nat q)) with (N.of_nat (Nat.pred q)) by lia. replace (N.of_nat q - 1) with (N.of_nat (q - 1)) by lia. replace (q - 1)%nat with (Nat.pred q) by lia.
    rewrite IH; [destruct (freshDN _ _ _); [f_equal; lia|reflexivity]|lia|]. intro G. split; f_equal; lia. }
  destruct (hitB (mkB p) (N.of_nat q)) eqn:H.
  - pose proof (hitB_ok _ _ Hp H) as F. pose proof (findpN_ge _ _ _ _ _ F) as R. destruct (I ltac:(lia)) as [-> ->]. rewrite lvlY_ok by exact F. apply St. exact F.
  - destruct (findpN 64 1 q (N.of_nat q)) as [p'|] eqn:F.
    + cbv zeta. rewrite !missB_ok. change (pNB (mkB p')) with (N.of_nat p'). rewrite lvlY_ok by exact F. apply St. reflexivity.
    + unfold lvlDN. rewrite F. reflexivity.
Qed.
Definition freshD0 (f q : nat) : option Z := freshDY f q (N.of_nat q) (mkB 1) (cR 1 (2 + (N.of_nat q - 1))) (cR 1 (3 + (N.of_nat q - 1))) 0.
Lemma freshD0_eq f q : freshD0 f q = freshDN f q (N.of_nat q).
Proof. unfold freshD0. rewrite freshDY_ok; [destruct (freshDN _ _ _); reflexivity|lia|]. intros _. split; reflexivity. Qed.

Local Close Scope N_scope.
Definition fastRestY (f q : nat) (T : tailT) (G0 A : N) : option (nat * N * N * N) :=
  if (Nat.leb 2 q && Nat.leb (q - 1) f && tailOK T)%bool then
    match freshD0 f q with
    | Some Dz =>
      let tot := (A + Z.to_N (Z.of_N (geoN q) + Dz))%N in
      if (tot <=? G0)%N then Some (1%nat, fresh 1, 2%N, tot) else None
    | None => None
    end
  else None.
Lemma fastRestY_spec f q T G0 A r : fastRestY f q T G0 A = Some r -> fdescS f q T (fresh q) 2 G0 A = r.
Proof. unfold fastRestY. rewrite freshD0_eq, freshDN_eq. exact (fastRest_spec f q T G0 A r). Qed.
(* one level, with the cells counted without the word *)
Definition flevelY (q : nat) (T : tailT) (s : N) : option N :=
  if (tail_eqb T tE || tail_eqb T t1)%bool then
    match lin3s9_fresh.findp 64 1 q with
    | Some p =>
      if (s =? 2 * lin3e0_fastphi.LpF q - 2)%N then Some (lin3s9_fresh.freshB q p)
      else Some (usedWQY (FO q T) s s + lin3s9_flev.cF q p)%N
    | None => flevelB6 q T s
    end
  else flevelB6 q T s.
Lemma flevelY_eq q T s : flevelY q T s = flevelB10 q T s.
Proof. unfold flevelY, flevelB10. rewrite usedWQY_eq, lin3s10_core.usedWQC_eq. reflexivity. Qed.
Definition fdescFY (fuel q : nat) (T : tailT) (s n G0 A : N) : nat * N * N * N :=
  match fuel with
  | O => (q, s, n, A)
  | S f =>
    if Nat.leb 2 q then
      match flevelY q T s with
      | Some b => if (A + b <=? G0)%N then
                    match fastRestY f (q - 1) T G0 (A + b)%N with
                    | Some r => r
                    | None => fdescS f (q - 1) T (fresh (q - 1)) 2%N G0 (A + b)%N
                    end
                  else (q, s, n, A)
      | None => (q, s, n, A)
      end
    else (q, s, n, A)
  end.
Lemma fdescFY_eq fuel q T s n G0 A : fdescFY fuel q T s n G0 A = fdescS fuel q T s n G0 A.
Proof.
  destruct fuel as [|f]; [reflexivity|]. cbn [fdescFY fdescS]. rewrite flevelY_eq. destruct (Nat.leb 2 q); [|reflexivity]. destruct (flevelB10 q T s) as [b|]; [|reflexivity].
  destruct (_ <=? _)%N; [|reflexivity]. destruct (fastRestY _ _ _ _ _) as [r|] eqn:E; [|reflexivity]. symmetry. exact (fastRestY_spec _ _ _ _ _ _ E).
Qed.
Definition fdesc_outY (v : lmv) (G : N) (Rt : option (list run)) : option (rcfg * list litem) :=
  match vdec v with
  | Some (FO q Tq, s) =>
    if ((2 <=? q)%nat && (s <=? 2 * lin3e0_fastphi.LpF q)%N && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FO q Tq) s)))%bool then
      match fdescFY q q (vT v) s (vn v) G 0%N with
      | (q', s', n', A') =>
        if Nat.leb (q' + 3) q then
          Some (lm_out (lin3s3_ret.stackN (toksN (S q') 1)) n' (enc (lin3e1b_fastphi2.phiONW2 q' s')) (vT v)
                  (match Rt with Some Rr => pushn S0 (G - A')%N Rr | None => [] end),
                [LTok (S (S q')) (q - 2 - q'); LRuns (lin3s3_ret.stackN [2%N; lin3s9_tok.tokT q s (vn v)] ++ vL0 v)])
        else None
      end
    else None
  | _ => None
  end.
Lemma fdesc_outY_eq v G Rt : fdesc_outY v G Rt = fdesc_outS v G Rt.
Proof.
  unfold fdesc_outY, fdesc_outS. destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try reflexivity. rewrite fdescFY_eq.
  destruct (_ && _)%bool; [|reflexivity]. destruct (fdescS _ _ _ _ _ _ _) as [[[q' s'] n'] A']. rewrite lin3s10_phi.phiONC_eq. reflexivity.
Qed.
Definition try_fdescY (v : lmv) (c : rcfg) : option (rcfg * list litem) :=
  if (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool then
  match vR v with
  | (S0, G) :: Rt => fdesc_outY v G (Some Rt)
  | [] => fdesc_outY v (N.shiftl 1 (N.of_nat (2 * length (vDg v) + 8))) None
  | _ => None
  end
  else None.
Lemma try_fdescY_eq v c : try_fdescY v c = try_fdescS v c.
Proof. unfold try_fdescY, try_fdescS. destruct (_ || _)%bool; [|reflexivity]. destruct (vR v) as [|[[] G] Rt]; rewrite ?fdesc_outY_eq; reflexivity. Qed.
Definition fd13G (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match lin3s10_lm.try_fdescB_v v c with
  | Some r => Some r
  | None => match try_fdescY v c with
            | Some (c1, ZL) => Some (appL c1 (lin3z04_vdsum.matF ZL), 0%N)
            | None => lin3s13_fdacc.try_fdesc12_vA v c
            end
  end.
Lemma fd13G_eq v c : fd13G v c = try_fdesc13_vA v c.
Proof.
  unfold fd13G, try_fdesc13_vA. destruct (try_fdescB_v v c); [reflexivity|]. rewrite try_fdescY_eq. destruct (try_fdescS v c) as [[c1 ZL]|] eqn:E; [|reflexivity].
  apply try_fdescS_spec in E. rewrite lin3z04_vdsum.matF_eq, E. reflexivity.
Qed.
Definition fd13Y : lsmac := lin3s15_lift.liftLR fd13G lin3s14_rfdesc.len3.
Lemma fd13Y_sound : LSound fd13Y.
Proof.
  intros x y k H. apply (lin3e47_frame.fd13T_sound x y k). rewrite <- H. unfold fd13Y, lin3e47_frame.fd13T, lin3s15_lift.liftLR.
  destruct x as [[[[[q LL] s] RR] Z] ZL]. destruct (len2 LL); [|reflexivity]. destruct (mklmvS _) as [v|]; [|reflexivity]. rewrite fd13G_eq. reflexivity.
Qed.
Definition fdescLRY (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match lin3c7_h2.mklmvSW2 c with
      | Some v => if lin3s14_rfdesc.len3 v then match try_fdescY v c with Some (c1, ZL1) => Some (((c1, Z), ZL1 ++ ZL), 0%N) | None => None end
                  else None
      | None => None
      end
    else None
  end.
Lemma fdescLRY_eq x : fdescLRY x = lin3s15_lift.fdescLR x.
Proof.
  destruct x as [[[[[q LL] s] RR] Z] ZL]. unfold fdescLRY, lin3s15_lift.fdescLR. rewrite lin3c7_h2.mklmvSW2_eq.
  destruct (len2 LL); [|reflexivity]. destruct (mklmvS _) as [v|]; [|reflexivity]. rewrite try_fdescY_eq. reflexivity.
Qed.
Definition fdescBlY (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, []), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match lin3z04_fdh.mklmvW2 c with
      | Some v => match try_fdescY v c with
                  | Some (c1, [t; LRuns l]) => Some (((c1, []), t :: LRuns l :: ZL), 0%N)
                  | _ => None
                  end
      | None => None
      end
    else None
  | _ => None
  end.
Lemma fdescBlY_eq x : fdescBlY x = lin3e47_frame.fdescBl x.
Proof.
  destruct x as [[[[[q LL] s] RR] Z] ZL]. unfold fdescBlY, lin3e47_frame.fdescBl. rewrite lin3z04_fdh.mklmvW2_eq.
  destruct Z; [|reflexivity]. destruct (len2 LL); [|reflexivity]. destruct (mklmv _) as [v|]; [|reflexivity]. rewrite try_fdescY_eq. reflexivity.
Qed.
Definition fd300Y : lsmac := lin3e47_frame.orF fdescLRY fdescBlY.
Lemma fd300Y_sound : LSound fd300Y.
Proof.
  intros x y k H. apply (lin3e47_frame.orF_sound _ _ lin3s15_lift.fdescLR_sound lin3e47_frame.fdescBl_sound x y k). rewrite <- H.
  unfold fd300Y, lin3e47_frame.orF. rewrite fdescLRY_eq, fdescBlY_eq. reflexivity.
Qed.
End lin3z09_fd.

Module lin3z09_iter.
(* Over the word map lin3z09_blkw.blkY (constant work per letter). *)
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s4_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s14_rsim lin3s19_end lin3s20_junc
 lin3s21_fold lin3e0_sim7 lin3s10_lm lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep lin3s14_rfdesc lin3s14_fb lin3s14_sim lin3s17_sim lin3s18_vdesc
 lin3r_rules lin3b2_walk lin3b2_shift lin3s11_chain lin3r_round lin3t_round lin3k_phi lin3b2_fast lin3s17_cross lin3t_rules lin3e12_ret lin3e17_ret
 lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_place lin3e20_zone lin3e20_asc lin3e11_left lin3s22_ident lin3s13_fdacc lin3e44_reach lin3e46_kern
 lin3e47_chain lin3e47_frame lin3s14_ffast lin3s14_fdesc lin3s11_train lin3r13_tlaw lin3r13_train lin3r14_win lin3r14_train lin3r14_mf lin3s7_blk
 lin3s7_cells lin3s7_child lin3s8_bor lin3s8_chain lin3s8_absorb lin3z09_reg.
Set Warnings "-abstract-large-number".
Import lin3e47_fast lin3c6_eng lin3z09_blkw lin3z09_word lin3z09_h2.
Definition canonFH (X : list lin3r_round.rt) (T : tailT) : option (fam * N) :=
  match lin3m3_child.rt2dg X 0 with
  | Some Dl =>
    match decodeY Dl T with
    | Some (Fm, sm) =>
      let PS := phiFNH2 Fm sm in
      if (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N && rts_eqb X (enc (fst PS)) && tail_eqb T (snd PS))%bool
      then Some (Fm, sm) else None
    | None => None
    end
  | None => None
  end.
Lemma canonFH_eq X T : canonFH X T = lin3m3_chain.canonF X T.
Proof.
  unfold canonFH, lin3m3_chain.canonF. destruct (lin3m3_child.rt2dg X 0); [|reflexivity].
  rewrite ?decodeY_eq. destruct (lin3e0_sim7.decodeW _ T) as [[Fm sm]|]; [|reflexivity]. cbv zeta. rewrite phiFNH2_eq. reflexivity.
Qed.
Fixpoint itlH (fuel : nat) (X : list lin3r_round.rt) (T : tailT) (G : N) (k u : nat) {struct fuel}
  : list lin3r_round.rt * tailT * nat * nat :=
  match fuel with
  | O => (X, T, k, u)
  | S f =>
    match roundT X T with
    | Some (Y, T', c) =>
      if (N.of_nat (u + c) <=? G)%N then
        match (if ((k <? 4) || (k mod 32 =? 0))%bool then canonFH Y T' else None) with
        | Some _ => (Y, T', S k, u + c)
        | None => itlH f Y T' G (S k) (u + c)
        end
      else (X, T, k, u)
    | None => (X, T, k, u)
    end
  end.
Lemma itlH_eq fuel : forall X T G k u, itlH fuel X T G k u = lin3s4_iter.itl fuel X T G k u.
Proof.
  induction fuel as [|f IH]; intros X T G k u; [reflexivity|]. cbn [itlH lin3s4_iter.itl].
  destruct (roundT X T) as [[[Y T'] c]|]; [|reflexivity].
  destruct (N.of_nat (u + c) <=? G)%N; [|reflexivity].
  destruct ((k <? 4) || (k mod 32 =? 0))%bool; [rewrite canonFH_eq|];
    [destruct (lin3m3_chain.canonF Y T'); [reflexivity|apply IH]|apply IH].
Qed.
(* the same loop, the used cells in binary *)
Fixpoint itlN (fuel : nat) (X : list lin3r_round.rt) (T : tailT) (G : N) (k : nat) (u : N) {struct fuel}
  : list lin3r_round.rt * tailT * nat * N :=
  match fuel with
  | O => (X, T, k, u)
  | S f =>
    match roundT X T with
    | Some (Y, T', c) =>
      let u' := (u + ofn c)%N in
      if (u' <=? G)%N then
        match (if (if k <? 4 then true else k mod 32 =? 0)%nat then canonFH Y T' else None) with
        | Some _ => (Y, T', S k, u')
        | None => itlN f Y T' G (S k) u'
        end
      else (X, T, k, u)
    | None => (X, T, k, u)
    end
  end.
Lemma itlN_eq fuel : forall X T G k u, itlN fuel X T G k (N.of_nat u) = let '(Z, T', k', u') := itlH fuel X T G k u in (Z, T', k', N.of_nat u').
Proof.
  induction fuel as [|f IH]; intros X T G k u; [reflexivity|]. cbn [itlH itlN]. cbv zeta.
  destruct (roundT X T) as [[[Y T'] c]|]; [|reflexivity]. rewrite ofn_eq, <- Nat2N.inj_add.
  destruct (N.of_nat (u + c) <=? G)%N; [|reflexivity]. change (if k <? 4 then true else k mod 32 =? 0) with ((k <? 4) || (k mod 32 =? 0))%bool.
  match goal with |- context [if ?b then canonFH Y T' else None] => destruct (if b then canonFH Y T' else None) end; [reflexivity|apply IH].
Qed.
Definition try_iterH (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vR v with
  | (S0, G) :: Rt =>
    match itlN lin3s4_iter.maxIter (vX v) (vT v) G 0 0%N with
    | (Z, T', k, u) =>
      if Nat.leb 2 k then
        Some (outT (vL0 v) (vn v + 3 * N.of_nat k) Z T' (pushn S0 (G - u) Rt), N.of_nat k)
      else None
    end
  | _ => None
  end.
Definition try_iterVH (v : lmv) (c : rcfg) : option (rcfg * N) := if wordShort_v v then try_iterH v c else None.
Lemma try_iterVH_eq v c : try_iterVH v c = try_iterVW v c.
Proof.
  unfold try_iterVH, try_iterVW, try_iterH, try_iterW. destruct (wordShort_v v); [|reflexivity].
  destruct (vR v) as [|[[] G] Rt]; [reflexivity| |reflexivity].
  rewrite (itlN_eq _ _ _ _ _ 0), itlH_eq. destruct (lin3s4_iter.itl _ _ _ _ _ _) as [[[Z T'] k] u]. rewrite outT_eq. reflexivity.
Qed.
End lin3z09_iter.

Module lin3zh_pack.
(* the two packed rules of the run for long trains of blocks: 407 (chain, words ending in tE) and 437 (absorb, words ending in t1).
   Both are one loop over the blocks right of the word; a step passes one block by arithmetic on (length, position, defect), or a whole regular train.
   Any other block stops the loop: the script goes on there with the single rules. *)
Import lin3s14_rsim lin3s19_end lin3s20_junc lin3s21_fold lin3e0_sim7 lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep lin3s14_rfdesc lin3s14_fb lin3s14_sim
 lin3s17_sim lin3s18_vdesc lin3b2_walk lin3b2_shift lin3s17_cross lin3t_rules lin3e12_ret lin3e17_ret lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_place
 lin3e20_zone lin3e20_asc lin3e11_left lin3s22_ident lin3s13_fdacc lin3e44_reach lin3e46_kern lin3e47_chain lin3s14_ffast lin3s14_fdesc lin3r13_tlaw
 lin3s7_blk lin3s7_cells lin3s8_bor lin3e47_fast lin3c6_eng lin3z09_kern lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle
 lin3b2_sim lin3b2_fast lin3s4_sim lin3s7_child lin3s8_chain lin3s8_absorb lin3r13_train lin3r14_win lin3r14_train lin3r14_mf lin3s10_lm lin3s11_tape
 lin3s11_frame lin3s11_train lin3s11_chain lin3r17_abs lin3s14_ltape lin3s14_lmove lin3e47_frame lin3z09_reg lin3z09_win lin3z09_blkw lin3z09_h2
 lin3z09_abs.
Definition stepF : Type := fam -> option fstate -> list run -> option (N * fam * N * fstate * list run).
Definition loopF : Type := fam -> N -> option fstate -> N -> list run -> list titem -> option sst.
(* one block, or the next item of the tape written out *)
Definition blockS (st : stepF) : loopF := fun F s f n R Z =>
  if len4 R then
    match st F f R with
    | Some (inc, F2, s2, f2, R2) => Some (F2, s2, Some f2, (n + inc)%N, R2, Z, 1%nat)
    | None => None
    end
  else
    match unfold1 Z with
    | Some (rs, Z1) => Some (F, s, f, n, R ++ rs, Z1, 0%nat)
    | None => None
    end.
Definition chainS : loopF := fun F s f n R Z =>
  match Z, R with
  | TReg p0 M :: Z', [] =>
    match f with
    | Some f0 =>
      let k := Nat.min (M - 1) (p0 - 1) in
      match (if Nat.leb 1 k then trainStepY F f0 p0 k else None) with
      | Some (inc, F2, s2, f2) => Some (F2, s2, Some f2, (n + inc)%N, [], TReg (p0 - k) (M - k) :: Z', 1%nat)
      | None =>
        match unfold1 Z with
        | Some (rs, Z1) => match unfold1 Z1 with Some (rs2, Z2) => Some (F, s, f, n, rs ++ rs2, Z2, 0%nat) | None => None end
        | None => None
        end
      end
    | None => None
    end
  | TReg p0 M :: Z', [(S0, G); (S1, six)] =>
    if ((six =? 6)%N && (G =? 6 * lin3e0_fastphi.LpF (S p0))%N)%bool
    then Some (F, s, f, n, [], TReg (S p0) (S M) :: Z', 0%nat)
    else blockS lin3c4_cdiv.chOD F s f n R Z
  | _, _ => blockS lin3c4_cdiv.chOD F s f n R Z
  end.
Definition absS : loopF := fun F s a n R Z =>
  match Z, R, a with
  | TReg p0 M :: Z', [(S0, G); (S1, six)], Some a0 =>
    if ((six =? 6)%N && (G + 4 =? 6 * lin3e0_fastphi.LpF (S p0))%N && Nat.leb 1 M)%bool then
      let k := Nat.min (M - 1) p0 in
      match trainStepAD F a0 p0 k with
      | Some (inc, F2, s2, a2) =>
        Some (F2, s2, Some a2, (n + inc)%N, [(S0, (6 * LpN (p0 - k) - 4)%N); (S1, 6%N)],
              TReg (Nat.pred (p0 - k)) (M - k - 1) :: Z', 1%nat)
      | None => blockS lin3c4_cdiv.absOD F s a n R Z
      end
    else blockS lin3c4_cdiv.absOD F s a n R Z
  | _, _, _ => blockS lin3c4_cdiv.absOD F s a n R Z
  end.
Definition Inv (I : fam -> N -> option fstate -> Prop) (F : fam) (s : N) (f : option fstate) : Prop := famOK F /\ (s <= maxSN F)%N /\ I F s f.
Definition LoopOK (I : fam -> N -> option fstate -> Prop) (g : loopF) : Prop :=
  forall F s f n R Z F2 s2 f2 n2 R2 Z2 d l0, Inv I F s f -> g F s f n R Z = Some (F2, s2, f2, n2, R2, Z2, d) ->
  Inv I F2 s2 f2 /\ runR l0 F s n R Z -[tm]->* runR l0 F2 s2 n2 R2 Z2.
Lemma blockS_sound I (st : stepF) :
  (forall F s f R inc F2 s2 f2 R2 l0 n, Inv I F s f -> st F f R = Some (inc, F2, s2, f2, R2) ->
     Inv I F2 s2 (Some f2) /\ cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den R 0inf) -[tm]->*
       cfgR l0 (N.to_nat inc + n) (enc (fst (phiFN F2 s2))) (tc (snd (phiFN F2 s2)) *> den R2 0inf)) ->
  (forall F f R inc F2 s2 f2 R2 X, len4 R = true -> st F f R = Some (inc, F2, s2, f2, R2) -> st F f (R ++ X) = Some (inc, F2, s2, f2, R2 ++ X)) ->
  LoopOK I (blockS st).
Proof.
  intros HS HA F s f n R Z F2 s2 f2 n2 R2 Z2 d l0 HI. unfold blockS. destruct (len4 R) eqn:HL.
  - destruct (st F f R) as [[[[[inc F3] s3] f3] R3]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <- <- <- <- _.
    destruct (HS _ _ _ _ _ _ _ _ _ l0 (N.to_nat n) HI (HA _ _ _ _ _ _ _ _ (matI Z) HL E)) as [H1 H2]. split; [exact H1|].
    unfold runR. replace (N.to_nat (n + inc)) with (N.to_nat inc + N.to_nat n)%nat by lia. exact H2.
  - destruct (unfold1 Z) as [[rs Z1]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <- <- <- <- _.
    split; [exact HI|]. unfold runR. rewrite (unfold1_spec _ _ _ E), app_assoc. apply evstep_refl.
Qed.
Lemma chOD_app F f R inc F2 s2 f2 R2 X : len4 R = true -> lin3c4_cdiv.chOD F f R = Some (inc, F2, s2, f2, R2) ->
  lin3c4_cdiv.chOD F f (R ++ X) = Some (inc, F2, s2, f2, R2 ++ X).
Proof. rewrite !lin3c4_cdiv.chOD_eq. apply chO_app. Qed.
Lemma absOD_app F a R inc F2 s2 a2 R2 X : len4 R = true -> lin3c4_cdiv.absOD F a R = Some (inc, F2, s2, a2, R2) ->
  lin3c4_cdiv.absOD F a (R ++ X) = Some (inc, F2, s2, a2, R2 ++ X).
Proof.
  destruct a as [[[[[LP xm] rho] Dv] b]|]; [|discriminate]. cbn [lin3c4_cdiv.absOD]. unfold lin3c4_cdiv.absFD.
  destruct (famPT F) as [P|]; [|discriminate]. destruct R as [|[[] G] [|[[] m] [|[[] h] [|r R']]]]; cbn [len4]; try discriminate.
  intros _. cbn [app]. destruct (_ && _)%bool; [|discriminate].
  destruct (lin3c4_cdiv.fastStep8D P rho Dv pDp (G + 4)) as [[[k1 rho2] D2]|]; [|discriminate].
  intro H. injection H as <- <- <- <- <-. rewrite <- (pushn_app _ _ (r :: R') X) by congruence. reflexivity.
Qed.
Lemma chainB_sound : LoopOK CInv (blockS lin3c4_cdiv.chOD).
Proof.
  apply blockS_sound; [|exact chOD_app]. intros F s f R inc F2 s2 f2 R2 l0 n (HF & Hs & HC) E. rewrite lin3c4_cdiv.chOD_eq in E.
  destruct (chO_sound F s f R inc F2 s2 f2 R2 l0 n HC E) as (A & B & C & D). exact (conj (conj A (conj B C)) D).
Qed.
Lemma absB_sound : LoopOK AInvO (blockS lin3c4_cdiv.absOD).
Proof.
  apply blockS_sound; [|exact absOD_app]. intros F s f R inc F2 s2 f2 R2 l0 n (HF & Hs & HA) E.
  destruct f as [a0|]; [|discriminate]. cbn [lin3c4_cdiv.absOD] in E. rewrite lin3c4_cdiv.absFD_eq in E.
  destruct (absF_sound F s a0 R inc F2 s2 f2 R2 l0 n Hs HA E) as (A & B & C & D). exact (conj (conj A (conj B C)) D).
Qed.
Lemma chainS_sound : LoopOK CInv chainS.
Proof.
  intros F s f n R Z F2 s2 f2 n2 R2 Z2 d l0 HI. pose proof HI as (HF & Hs & HC). unfold chainS.
  destruct Z as [|[r|p0 M] Z']; [apply chainB_sound; exact HI|apply chainB_sound; exact HI|].
  destruct R as [|[[] G] [|[[] six] [|r3 R3]]]; try (apply chainB_sound; exact HI).
  - destruct f as [f0|]; [|discriminate]. set (k := Nat.min (M - 1) (p0 - 1)).
    destruct (if Nat.leb 1 k then trainStepY F f0 p0 k else None) as [[[[inc F3] s3] f3]|] eqn:Et.
    + destruct (Nat.leb 1 k) eqn:Ek; [|discriminate]. rewrite trainStepY_eq in Et.
      intro H. injection H as <- <- <- <- <- <- _. apply Nat.leb_le in Ek.
      destruct (trainStep_items p0 M k Z' ltac:(lia) ltac:(lia) ltac:(lia)) as (Hh & E1 & E2).
      destruct (trainStep_chRun F s f0 p0 k _ ((S1, 6%N) :: regRuns (Nat.pred (p0 - k)) (M - k - 1) ++ matI Z') inc F3 s3 f3 HC Et Hh) as [_ Hr].
      destruct (chRun_sound k F s f0 _ inc F3 s3 f3 _ _ l0 (N.to_nat n) HC Hr) as (HF3 & Hs3 & HC3 & R1).
      split; [exact (conj HF3 (conj Hs3 HC3))|]. unfold runR. cbn [app]. rewrite E1, <- E2.
      replace (N.to_nat (n + inc)) with (N.to_nat inc + N.to_nat n)%nat by lia. exact R1.
    + destruct (unfold1 (TReg p0 M :: Z')) as [[rs Z1]|] eqn:E1; [|discriminate].
      destruct (unfold1 Z1) as [[rs2 Z2']|] eqn:E2; [|discriminate]. intro H. injection H as <- <- <- <- <- <- _.
      split; [exact HI|]. unfold runR. cbn [app].
      rewrite (unfold1_spec _ _ _ E1), (unfold1_spec _ _ _ E2), app_assoc. apply evstep_refl.
  - destruct ((six =? 6)%N && (G =? 6 * lin3e0_fastphi.LpF (S p0))%N)%bool eqn:Eb; [|apply chainB_sound; exact HI].
    apply andb_prop in Eb as [E6 EG]. apply N.eqb_eq in E6. apply N.eqb_eq in EG. rewrite lin3e0_fastphi.LpF_eq in EG. subst six G.
    intro H. injection H as <- <- <- <- <- <- _. split; [exact HI|]. unfold runR. cbn [app]. rewrite <- fold1_spec. apply evstep_refl.
Qed.
Lemma absS_sound : LoopOK AInvO absS.
Proof.
  intros F s a n R Z F2 s2 a2 n2 R2 Z2 d l0 HI. pose proof HI as (HF & Hs & HA). unfold absS.
  destruct Z as [|[r|p0 M] Z']; [apply absB_sound; exact HI|apply absB_sound; exact HI|].
  destruct R as [|[[] G] [|[[] six] [|r3 R3]]]; try (apply absB_sound; exact HI).
  destruct a as [a0|]; [|apply absB_sound; exact HI].
  destruct ((six =? 6)%N && (G + 4 =? 6 * lin3e0_fastphi.LpF (S p0))%N && Nat.leb 1 M)%bool eqn:Eb; [|apply absB_sound; exact HI].
  cbv zeta. set (k := Nat.min (M - 1) p0). rewrite trainStepAD_eq.
  destruct (trainStepA F a0 p0 k) as [[[[inc F3] s3] a3]|] eqn:Et; [|apply absB_sound; exact HI].
  intro H. injection H as <- <- <- <- <- <- _.
  apply andb_prop in Eb as [Eb E1]. apply andb_prop in Eb as [E6 EG].
  apply N.eqb_eq in E6. apply N.eqb_eq in EG. apply Nat.leb_le in E1. subst six. rewrite lin3e0_fastphi.LpF_eq in EG.
  destruct (trainStepA_items p0 M k Z' ltac:(lia) ltac:(lia)) as (Hh & EI1 & EI2).
  destruct (trainStepA_abRun F s a0 p0 k _ ((S1, 6%N) :: regRuns (Nat.pred (p0 - k)) (M - k - 1) ++ matI Z') inc F3 s3 a3 HA Et Hh) as [_ Hr].
  destruct (abRun_sound (S k) F s a0 _ inc F3 s3 a3 _ _ l0 (N.to_nat n) HA Hr) as (HF3 & Hs3 & HA3 & R1).
  split; [exact (conj HF3 (conj Hs3 HA3))|]. unfold runR.
  replace G with (6 * LpN (S p0) - 4)%N by lia.
  rewrite <- EI1, EI2 in R1.
  replace (N.to_nat (n + inc)) with (N.to_nat inc + N.to_nat n)%nat by lia. exact R1.
Qed.
Fixpoint loop (g : loopF) (fuel : nat) (F : fam) (s : N) (f : option fstate) (n : N) (R : list run) (Z : list titem) (st : nat) :
  fam * N * N * list run * list titem * nat :=
  match fuel with
  | O => (F, s, n, R, Z, st)
  | S fl => match g F s f n R Z with Some (F2, s2, f2, n2, R2, Z2, d) => loop g fl F2 s2 f2 n2 R2 Z2 (d + st) | None => (F, s, n, R, Z, st) end
  end.
Lemma loop_sound I g : LoopOK I g -> forall fuel F s f n R Z st F' s' n' R' Z' st' l0, Inv I F s f ->
  loop g fuel F s f n R Z st = (F', s', n', R', Z', st') -> runR l0 F s n R Z -[tm]->* runR l0 F' s' n' R' Z'.
Proof.
  intros HG fuel. induction fuel as [|fl IH]; intros F s f n R Z st F' s' n' R' Z' st' l0 HI H; cbn [loop] in H.
  - injection H as <- <- <- <- <- _. apply evstep_refl.
  - destruct (g F s f n R Z) as [[[[[[[F2 s2] f2] n2] R2] Z2] d]|] eqn:E.
    + destruct (HG _ _ _ _ _ _ _ _ _ _ _ _ _ l0 HI E) as [HI2 R1]. eapply evstep_trans; [exact R1|]. exact (IH _ _ _ _ _ _ _ _ _ _ _ _ _ l0 HI2 H).
    + injection H as <- <- <- <- <- _. apply evstep_refl.
Qed.
(* the rule: read the word, run the loop, write the word *)
Definition packV (fu : nat) (g : loopF) (an : fam -> N -> option fstate) (v : lmv) : smac := fun sc =>
  let '(_, Z) := sc in
  match vdec v with
  | Some (Fm, sm) =>
    if (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N &&
        list_nat_eqb (vDg v) (fst (phiv (vphi v) Fm sm)) && tail_eqb (vT v) (snd (phiv (vphi v) Fm sm)))%bool then
      match loop g fu Fm sm (an Fm sm) (vn v) (vR v) Z 0 with
      | (_, _, _, _, _, O) => None
      | (F', s', n', R', Z', S _) => let PS := phiFNH2 F' s' in Some ((outY (vL0 v) n' (fst PS) (snd PS) R', Z'), 0%N)
      end
    else None
  | None => None
  end.
Definition packM fu g an : smac := fun sc => match mklmvS (fst sc) with Some v => packV fu g an v sc | None => None end.
Lemma packM_sound I fu g an : LoopOK I g -> (forall F s, I F s (an F s)) -> SMSound (packM fu g an).
Proof.
  intros HG HA [c Z] [c' Z'] k. unfold packM, packV. cbn [fst].
  destruct (mklmvS c) as [v|] eqn:Ev; [|discriminate]. destruct (vdec v) as [[Fm sm]|] eqn:Ed; [|discriminate].
  destruct (famOKb Fm && _ && _ && _)%bool eqn:Eb; [|discriminate].
  destruct (loop g _ Fm sm (an Fm sm) (vn v) (vR v) Z 0) as [[[[[F' s'] n'] R'] Z1] [|st]] eqn:EL; [discriminate|].
  intro H. injection H as <- <- <-.
  destruct (mklmvS_spec _ _ Ev) as [Hm HX]. destruct (mklmv_den _ _ (HX (matI Z))) as [Hd _].
  destruct (mklmv_inv _ _ Hm) as (LL & RR & n & L0 & Dg & T & R0 & Ec & _ & _ & _ & Evv).
  assert (Hphi : vphi v = phiOpt (Some (Fm, sm))) by (rewrite Evv in Ed |- *; cbn in Ed |- *; rewrite Ed; reflexivity).
  rewrite Hphi, phiv_eq, lin3e1b_fastphi2.phiFNW2_eq in Eb.
  apply andb_prop in Eb as [Eb E4]. apply andb_prop in Eb as [Eb E3]. apply andb_prop in Eb as [HF Hs].
  apply famOKb_sound in HF. apply N.leb_le in Hs. rewrite lin3e0_fastphi.maxSNW_eq in Hs.
  apply list_nat_eqb_eq in E3. apply tail_eqb_eq in E4.
  assert (HXv : vX v = enc (vDg v)) by (rewrite Evv; reflexivity).
  pose proof (loop_sound I g HG _ Fm sm _ (vn v) (vR v) Z 0 F' s' n' R' Z1 (S st) (den (vL0 v) 0inf) (conj HF (conj Hs (HA Fm sm))) EL) as Hr.
  unfold runR in Hr. rewrite <- E3, <- E4, <- HXv in Hr. apply multistep_evstep_iff in Hr. destruct Hr as [t Ht].
  exists t. split; [lia|]. cbn [sden]. rewrite Hd, outY_eq, lm_out_app, lm_out_den, phiFNH2_eq, lin3e1b_fastphi2.phiFNW2_eq. exact Ht.
Qed.
Lemma packV_appL fu g an : LocalLS (packV fu g an).
Proof.
  intros v c c2 Z X. unfold packV, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  destruct (vdec v) as [[Fm sm]|]; [|reflexivity]. destruct (_ && _)%bool; [|reflexivity].
  destruct (loop _ _ _ _ _ _ _ _ _) as [[[[[F' s'] n'] R'] Z1] [|st]]; [reflexivity|]. cbv zeta. rewrite !outY_eq. reflexivity.
Qed.
Lemma pack_sound I fu g an : LoopOK I g -> (forall F s, I F s (an F s)) -> LSound (liftSLvW2 (packV fu g an)).
Proof.
  intros HG HA x y k E. rewrite (liftSLvW2_eq (packV fu g an) (packV fu g an) x (fun _ _ => eq_refl)) in E.
  refine (liftSLv_sound (packV fu g an) (packM fu g an) (packM_sound I fu g an HG HA) _ (packV_appL fu g an) x y k E).
  intros c Z v H. unfold packM. cbn [fst]. rewrite H. reflexivity.
Qed.
Lemma anaAH_ok F s : AInvO F s (anaAH F s).
Proof.
  replace (anaAH F s) with (anaA F s); [apply anaA_ok|].
  unfold anaAH, anaA. destruct (famPT F); [|reflexivity]. cbv zeta. rewrite !blkY_W2. reflexivity.
Qed.
Definition chainY : lsmac := liftSLvW2 (packV lin3s5_absorb.fuL chainS anaCH2).
Lemma chainY_sound : LSound chainY.
Proof. unfold chainY. generalize lin3s5_absorb.fuL. intro fu. apply (pack_sound CInv _ _ _ chainS_sound). intros F s. rewrite anaCH2_eq. apply anaC_ok. Qed.
Definition absY : lsmac := liftSLvW2 (packV lin3s5_absorb.fuL absS anaAH).
Lemma absY_sound : LSound absY.
Proof. unfold absY. generalize lin3s5_absorb.fuL. intro fu. exact (pack_sound AInvO _ _ _ absS_sound anaAH_ok). Qed.
End lin3zh_pack.

Module lin3z09_eng.
(* the rules of the scripted run; the run itself: lin3zh_engine.
   (a) the word map has constant work per letter (lin3z09_blkw.blkY) and the jump searches count cells without words (lin3z09_kern);
   (b) the fold of regular trains (lin3s21_fold.foldL) is not tried after every move: the script says where (index + 10000000);
   (c) walk does not measure the left list; the window rules are called directly and not through the dispatcher.
   Every rule is sound. *)
(* ---------- 422 ---------- *)
Import Lia Individual62 ES_v3 lin3b1_jump lin3b2_rle lin3s4_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s19_end lin3s20_junc lin3s21_fold
 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b2_fast lin3e0_sim7 lin3s10_lm lin3s14_rbase lin3s14_rmac1 lin3s14_rmac2 lin3s15_child
 lin3s16_ctrain lin3s11_chain lin3s14_rsim lin3b2_walk lin3b2_shift lin3b2_sim lin3s14_lmove lin3s14_fb lin3e47_chain lin3e47_frame lin3e47_fast
 lin3c6_eng lin3z09_h2 lin3z09_fin lin3z09_iter lin3z09_abs lin3z09_cross lin3z09_crossy lin3z09_child lin3z09_m9 lin3z09_reg lin3z09_aw lin3z09_fold
 lin3z09_fd lin3zh_pack lin3e11_left List Arith NArith ZArith Bool ListNotations.
Definition m9V (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if atG v then
    match at_lmY v c with
    | Some r => Some r
    | None =>
      let '(_, _, _, RR) := c in
      if (rlen 2 RR && hasNZ RR)%bool then
        match lin3b2_walk.walk_move c with
        | Some r => Some r
        | None => if is_wc c then macro c else
                  if shiftOK c then match lin3b2_shift.shift c with Some r => Some r | None => macro c end else None
        end
      else None
    end
  else None.
Lemma m9V_eq v c : m9V v c = m9X v c.
Proof. unfold m9V, m9X. rewrite at_lmY_eq. reflexivity. Qed.
Definition res13Y (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if resumeGuard_v v then
    match m9V v c with
    | Some (c1, k1) =>
      match mklmvSW2 c1 with
      | Some v1 =>
        if rlen 2 (vR v1) then if childGY v1 then
          match lin3c1_cfast2.try_bcovf2 c1 with
          | Some (c2, k2) => Some (c2, (k1 + k2)%N)
          | None =>
            match try_childX 4 lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC v1 c1 with
            | Some (c2, k2) => Some (c2, (k1 + k2)%N)
            | None => match lin3s5_child.try_child2 c1 with Some (c2, k2) => Some (c2, (k1 + k2)%N) | None => None end
            end
          end
        else None else None
      | None => None
      end
    | None => None
    end
  else None.
Lemma childTD_10 t v c : mklmvS c = Some v ->
  try_childX t lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC v c = lin3s9_child.try_child10 c.
Proof.
  intro H. rewrite try_childX_eq.
  exact (try_child10F_v_eq _ _ _ c v (proj1 (mklmvS_spec _ _ H))).
Qed.
Lemma res13Y_eq v c : res13Y v c = res13X v c.
Proof.
  unfold res13Y, res13X. destruct (resumeGuard_v v); [|exact eq_refl].
  rewrite m9V_eq. destruct (m9X v c) as [[c1 k1]|]; [|exact eq_refl]. rewrite mklmvSW2_eq. destruct (mklmvS c1) as [v1|] eqn:Ev; [|exact eq_refl].
  destruct (rlen 2 (vR v1)); [|exact eq_refl]. rewrite childGY_eq. destruct (childG v1); [|exact eq_refl]. cbn [andb].
  unfold lin3s5_resume.orM. rewrite lin3c1_cfast2.try_bcovf2_eq, (childTD_10 _ _ _ Ev).
  destruct (lin3m3_ovf.try_bcovf c1) as [[c2 k2]|]; [exact eq_refl|].
  destruct (lin3s9_child.try_child10 c1) as [[c2 k2]|]; exact eq_refl.
Qed.
Definition try_resumeY : smac := fun sc => let '(c, Z) := sc in
  match mklmvSW2 c with
  | Some v => match res13Y v c with Some (c', k) => Some ((c', Z), k) | None => None end
  | None => None
  end.
Lemma try_resumeY_eq sc : try_resumeY sc = try_resume13_s sc.
Proof. destruct sc as [c Z]. unfold try_resumeY, try_resume13_s. rewrite mklmvSW2_eq. destruct (mklmvS c) as [v|]; [|exact eq_refl]. rewrite res13Y_eq. exact eq_refl. Qed.
Theorem try_resumeY_sound : SMSound try_resumeY.
Proof. intros a b k H. rewrite try_resumeY_eq in H. exact (try_resume13_s_sound a b k H). Qed.

Definition mklmvX (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some R' => Some (mkvW2 n L0 Dg T R')
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma mklmvX_eq c : mklmvX c = mklmv c.
Proof. destruct c as [[[q LL] s] RR]. unfold mklmvX, mklmv. dmw ltac:(rewrite ?mkvW2_eq). Qed.
Definition juncX (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    if smallRuns Z then
      let c2 := appR c (matI Z) in
      let '(_, LL, _, _) := c in
      if len2 LL then
        match mklmvX c2 with
        | Some v => match try_junc_v2 v c2 with Some (c', k) => Some (((c', []), ZL), k) | None => None end
        | None => None
        end
      else None
    else None
  end.
Lemma juncX_eq x : juncX x = juncT x.
Proof. destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold juncX, juncT. rewrite mklmvX_eq. exact eq_refl. Qed.
Lemma juncX_sound : LSound juncX.
Proof. intros x y k H. rewrite juncX_eq in H. exact (juncT_sound x y k H). Qed.
(* ---------- the rules, none followed by the fold ---------- *)
Definition vY (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : lsmac := liftLRW2 g guard.
Lemma vY_sound g guard : LSound (lin3s15_lift.liftLR g guard) -> LSound (vY g guard).
Proof. intros H x y k E. unfold vY in E. rewrite (liftLRW2_eq g g guard x (fun _ _ => eq_refl)) in E. exact (H x y k E). Qed.
Lemma liftLRW2_g g G1 G2 x : (forall v, G1 v = G2 v) -> liftLRW2 g G1 x = liftLRW2 g G2 x.
Proof.
  intro H. destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold liftLRW2. destruct (len2 LL); [|reflexivity].
  destruct (mklmvSW2 _) as [v|]; [|reflexivity]. rewrite H. reflexivity.
Qed.
Definition childY : lsmac := vY (try_childX 4 lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) childGY.
Lemma childY_sound : LSound childY.
Proof.
  intros x y k E. unfold childY, vY in E. rewrite (liftLRW2_g _ childGY childG x childGY_eq) in E.
  rewrite (liftLRW2_eq (try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) _ childG x (fun v c => try_childX_eq _ _ _ _ v c)) in E.
  revert E. apply (lin3s15_lift.liftLR_sound _ _ lin3s9_child.try_child10 lin3s9_child.try_child10_sound (fun c v H => try_child10F_v_eq _ _ _ c v H) child10_local).
  intros v c c2 X. apply lin3s15_child.child10_appL.
Qed.
Definition iterY : lsmac := liftLRW2 try_iterVH iterG.
Lemma iterY_sound : LSound iterY.
Proof.
  intros x y k E. apply (iterT_sound x y k). rewrite <- E. symmetry. apply liftLRW2_eq. intros v c. rewrite try_iterVH_eq. apply try_iterVW_eq.
Qed.

Definition aendY : lsmac := wY (gVY try_aendY lin3e4_loc.aendG).
Lemma aendY_sound : LSound aendY.
Proof.
  apply wY_sound. intros c c' k H. apply (lin3e4_loc.aend_wloc c c' k). rewrite <- H. unfold gVY, lin3e4_loc.gV. rewrite mklmvSW2_eq.
  destruct (mklmvS c) as [v|]; [|reflexivity]. rewrite try_aendY_eq. reflexivity.
Qed.
Local Opaque wtryY lin3r4_win.wordW.
Theorem winY_local : LocalV try_winY winG.
Proof.
  intros v c c2 c' k X Hg H. unfold winG in Hg. unfold try_winY in H |- *. cbn [vapp vT vR vX vL0 vn vDg].
  destruct (vDg v) as [|[|[|[]]] Ds]; try discriminate.
  destruct (lin3r4_win.wordW lin3r4_win.WRUNS (vR v)) as [W|] eqn:EW; [|discriminate].
  destruct (strip W (vR v)) as [R''|] eqn:ES; [|discriminate].
  destruct R'' as [|[[] z] [|r2 R2]]; try discriminate.
  rewrite (wordW_app _ _ _ _ X EW ES) by congruence.
  match type of H with (if ?b then _ else _) = _ => destruct b end; [|discriminate].
  rewrite (strip_app _ _ _ X ES).
  destruct (wtryY _ _ _ _ _ _) as [[[U x] [[[[K Ld'] T'] z'] k']]|]; [|discriminate].
  match type of H with context [rest_take ?a ?b] =>
    revert H; destruct (rest_take a b) as [R3|] eqn:ER; intro H; [|discriminate] end.
  assert (HR3 : R3 <> []).
  { unfold rest_take in ER. match type of ER with context [(?u <=? z)%N] => destruct (u <=? z)%N end.
    - injection ER as <-. apply pushn_ne. discriminate.
    - discriminate. }
  rewrite (rest_take_app _ _ _ X ER HR3).
  injection H as <- <-. rewrite !outY_eq, lm_out_app, (pushn_app _ _ R3 X HR3). reflexivity.
Qed.
Local Transparent wtryY lin3r4_win.wordW.
Lemma winY_sound : LSound (vY try_winY winG).
Proof.
  apply vY_sound, (lin3s15_lift.liftLR_sound _ _ lin3r4_win.try_win lin3r4_win.try_win_sound (fun c v H => try_winY_eq c v H) winY_local).
  intros v c c2 X. unfold try_winY, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. dm; reflexivity.
Qed.
(* the rules without a faster copy, called without the fold *)
Definition restY (j : N) : lsmac :=
  (if j =? 420 then orF sweepRT sweepT
   else if (j =? 303) || (j =? 333) then e_loc
   else noneL)%N.
Lemma restY_sound j : LSound (restY j).
Proof.
  unfold restY. repeat match goal with |- LSound (if ?b then _ else _) => destruct b end.
  - exact e_sw_sound.
  - exact e_loc_sound.
  - exact noneL_sound.
Qed.
(* Place with the word-free budget *)
Local Open Scope N_scope.
Definition placeBY (P : nat) (s G : N) : option N :=
  if s <=? 2 * lin3b1_jump.LpN (S P) then
    let b := bOfY (S P) s in
    if b <=? G then
      let y := (Z.of_N (G - b) - lin3s9_uo.UoQ P - lin3s6_kd.KdC P)%Z in
      if (0 <=? y)%Z then Some (Z.to_N y) else None
    else None
  else None.
Lemma placeBY_eq P s G : placeBY P s G = lin3s17_place.placeBf P s G.
Proof.
  unfold placeBY, lin3s17_place.placeBf. rewrite lin3s17_fast.bOfF_eq, bOfY_eq. cbv zeta. destruct (s <=? _); [|reflexivity]. reflexivity.
Qed.
Definition placeMoveY (x : lscfg) : option (lscfg * nat) :=
  match canonArrY x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P) && (P <=? 70000) && (foldMin <=? P - 1))%nat then
      match placeBY P s G with
      | Some g => Some (placeOutT P (6 + 3 * s + n) g L0 Rt Z, P)
      | None => None
      end
    else None
  | _ => None
  end.
Lemma placeMoveY_eq x : placeMoveY x = placeMoveT x.
Proof.
  unfold placeMoveY, placeMoveT. rewrite canonArrY_eq. destruct (lin3s17_cross.canonArrS x) as [[[[[[[q s] n] G] L0] Rt] Z]|]; [|reflexivity].
  destruct q as [|P]; [reflexivity|]. rewrite placeBY_eq. reflexivity.
Qed.
Lemma placeMoveY_sound x y k : placeMoveY x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof. rewrite placeMoveY_eq. apply placeMoveT_sound. Qed.
Definition ruleY (j : N) : lsmac :=
  if j =? 402 then walkY else if j =? 340 then peelA
  else if (j =? 499) || (j =? 99) || (j =? 302) || (j =? 332) then e_m9Y
  else if j =? 422 then liftS try_resumeY
  else if (1000000 <=? j) && (j <? 2000000) then evm crossMoveY
  else if (2000000 <=? j) && (j <? 3000000) then evm placeMoveY
  else if j =? 336 then childY
  else if j =? 407 then chainY
  else if j =? 418 then iterY
  else if j =? 437 then absY
  else if j =? 416 then vY try_contact_v contactG
  else if j =? 424 then vY try_ddj_v ddjG
  else if j =? 426 then vY try_winY winG
  else if j =? 415 then fd13Y
  else if j =? 300 then foY fd300Y
  else if j =? 425 then foY juncX
  else if j =? 404 then lVY try_bcovf_v bcovfG
  else if j =? 609 then aendY
  else if j =? 427 then e_loc
  else if (j =? 2) || (j =? 301) then walkY
  else restY j.
Lemma ruleY_sound j : LSound (ruleY j).
Proof.
  unfold ruleY. repeat match goal with |- LSound (if ?b then _ else _) => destruct b end.
  - exact walkY_sound.
  - exact peelA_sound.
  - exact e_m9Y_sound.
  - exact (liftS_sound _ try_resumeY_sound).
  - exact (evm_sound _ crossMoveY_sound).
  - exact (evm_sound _ placeMoveY_sound).
  - exact childY_sound.
  - exact chainY_sound.
  - exact iterY_sound.
  - exact absY_sound.
  - apply vY_sound. exact contactT_sound.
  - apply vY_sound. exact ddjT_sound.
  - exact winY_sound.
  - exact fd13Y_sound.
  - apply foY_sound. exact fd300Y_sound.
  - exact (foY_sound _ juncX_sound).
  - apply lVY_sound. exact try_bcovf_s_sound.
  - exact aendY_sound.
  - exact e_loc_sound.
  - exact walkY_sound.
  - apply restY_sound.
Qed.
End lin3z09_eng.

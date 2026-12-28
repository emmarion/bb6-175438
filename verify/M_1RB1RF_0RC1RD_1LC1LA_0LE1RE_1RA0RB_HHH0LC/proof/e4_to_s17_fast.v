(* 6 former files, each a module of its old name. *)
From L3 Require lin3e15_psi lin3e15_ucls lin3e9_inv.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk b2_to_s4_sim c1_to_s8_bor d25_to_s5_absorb d27_to_s14_ffast e0_to_e0_fastphi e1b_to_e1b_sim8 e9_to_e16_pi
 m3_to_s6_dd r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s11_frame.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s10_lm lin3s11_tape.
Definition smac := scfg -> option (scfg * N).
Definition SMSound (f : smac) : Prop := forall c c' k, f c = Some (c', k) -> LB (sden c) (sden c') k.
Lemma strip_app A : forall RR R' X, strip A RR = Some R' -> strip A (RR ++ X) = Some (R' ++ X).
Proof.
  induction A as [|[b n] A IH]; intros RR R' X H; cbn in H |- *.
  - injection H as <-. reflexivity.
  - destruct RR as [|[b' n'] RR]; [discriminate|]. cbn [app].
    destruct (sym_eqb b b' && N.eqb n n')%bool; [|discriminate]. apply IH, H.
Qed.
Lemma pushn_app b n R X : R <> [] -> pushn b n (R ++ X) = pushn b n R ++ X.
Proof.
  intro HR. destruct n as [|p]; [reflexivity|]. destruct R as [|[b' k] R]; [congruence|].
  cbn [app pushn]. destruct (sym_eqb b b'); reflexivity.
Qed.
Lemma parse_go7_app n : forall RR acc Dg T R2 X, (length RR <= n)%nat -> parse_go7 RR acc = Some (Dg, T, R2) ->
  (2 <= length R2)%nat -> parse_go7 (RR ++ X) acc = Some (Dg, T, R2 ++ X).
Proof.
  induction n as [|n IH]; intros RR acc Dg T R2 X Hl H H2.
  - destruct RR; [|cbn in Hl; lia]. cbn in H. injection H as _ _ <-. cbn in H2. lia.
  - destruct RR as [|[[] a] R1].
    + cbn in H. injection H as _ _ <-. cbn in H2. lia.
    + destruct R1 as [|[[] j] R2'].
      * cbn in H. injection H as _ _ <-. cbn in H2. lia.
      * cbn [app]. cbn [parse_go7] in H |- *. injection H as <- <- <-. reflexivity.
      * cbn [app]. cbn [parse_go7] in H |- *.
        destruct (a <=? dmax)%N; [|injection H as <- <- <-; reflexivity].
        destruct (j / 3 =? 0)%N.
        -- destruct (j =? 2)%N; [|discriminate].
           destruct (a =? 1)%N; [injection H as <- <- <-; reflexivity|].
           destruct (a =? 2)%N; [injection H as <- <- <-; reflexivity|discriminate].
        -- destruct (j / 3 <=? qmax)%N; [|discriminate].
           destruct (j mod 3 =? 0)%N.
           ++ apply IH; [cbn in Hl; lia | exact H | exact H2].
           ++ destruct (j mod 3 =? 1)%N; injection H as <- <- <-; reflexivity.
    + cbn [app]. cbn [parse_go7] in H |- *. injection H as <- <- <-. reflexivity.
Qed.
Definition parse7R (RR : list run) : option (list nat * tailT * list run) :=
  match RR with
  | (S0, a) :: R1 => if (1 <=? a)%N then parse_go7 ((S0, a - 1)%N :: R1) [] else None
  | _ => None
  end.
Lemma parse7_R RR : parse7 RR = match parse7R RR with Some (Dg, T, _) => Some (Dg, T) | None => None end.
Proof. destruct RR as [|[[] a] R1]; try reflexivity. cbn. destruct (1 <=? a)%N; reflexivity. Qed.
Lemma parse7R_app RR Dg T R2 X : parse7R RR = Some (Dg, T, R2) -> (2 <= length R2)%nat ->
  parse7R (RR ++ X) = Some (Dg, T, R2 ++ X).
Proof.
  destruct RR as [|[[] a] R1]; try discriminate. cbn [parse7R app].
  destruct (1 <=? a)%N; [|discriminate]. intros H H2.
  exact (parse_go7_app (length ((S0, (a - 1)%N) :: R1)) _ [] Dg T R2 X (le_n _) H H2 : parse_go7 ((S0, (a - 1)%N) :: R1 ++ X) [] = _).
Qed.
Definition mklmvS (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7R RR with
      | Some (Dg, T, _ :: _ :: _) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some R' => Some (mkv n L0 Dg T R')
        | None => None
        end
      | _ => None
      end
    | None => None
    end
  | _ => None
  end.
Definition vapp (v : lmv) (X : list run) : lmv :=
  LMV (vn v) (vL0 v) (vDg v) (vT v) (vR v ++ X) (vX v) (vdec v) (vphi v) (vP v) (vmem v).
Theorem mklmvS_spec c v : mklmvS c = Some v -> mklmv c = Some v /\ forall X, mklmv (appR c X) = Some (vapp v X).
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [mklmvS]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7R RR) as [[[Dg T] [|r1 [|r2 R2]]]|] eqn:E2; try discriminate.
  destruct (strip _ RR) as [R'|] eqn:E3; [|discriminate].
  intro H. injection H as <-. split.
  - cbn [mklmv]. rewrite E1, parse7_R, E2, E3. reflexivity.
  - intro X. cbn [appR mklmv]. rewrite E1, parse7_R, (parse7R_app _ _ _ _ X E2) by (cbn; lia).
    rewrite (strip_app _ _ _ X E3). reflexivity.
Qed.
Lemma lm_out_app L0 n X T R2 Y : appR (lm_out L0 n X T R2) Y = lm_out L0 n X T (R2 ++ Y).
Proof. unfold lm_out. cbn [appR]. rewrite app_assoc. reflexivity. Qed.
Definition LocalV (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : Prop :=
  forall v c c2 c' k X, guard v = true -> g v c = Some (c', k) -> g (vapp v X) c2 = Some (appR c' X, k).
Definition ddjG (v : lmv) : bool := match vR v with _ :: _ :: _ :: _ :: _ :: _ :: _ => true | _ => false end.
Theorem ddj_local : LocalV try_ddj_v ddjG.
Proof.
  intros v c c2 c' k X Hg H. unfold ddjG in Hg. unfold try_ddj_v in H |- *. cbn [vapp vT vR vX vL0 vn].
  destruct (tail_eqb (vT v) t1); [|discriminate].
  destruct (vR v) as [|[[] g] [|[[] a] [|[[] b] [|[[] d] [|[[] Hh] [|r Rt]]]]]]; try discriminate.
  cbn [app]. destruct (_ && _)%bool; [|discriminate].
  destruct (lin3d28_dd.ddcontact (vX v)) as [Y|]; [|discriminate].
  injection H as <- <-. rewrite lm_out_app, <- (pushn_app _ _ (r :: Rt) X) by congruence. reflexivity.
Qed.
Definition len2 (R : list run) : bool := match R with _ :: _ :: _ => true | _ => false end.
End lin3s11_frame.

Module lin3e4_loc.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3s4_sim lin3s11_tape lin3s11_frame lin3s12_sweep.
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
Lemma denote_R q LL s R1 R2 : den R1 0inf = den R2 0inf -> denote (q, LL, s, R1) = denote (q, LL, s, R2).
Proof. intro H. rewrite !denote_eq, H. reflexivity. Qed.
Theorem wloc_of (f m : mac) : MSound m ->
  (forall c c' k X, f c = Some (c', k) -> exists c'', m (appR c X) = Some (c'', k) /\ denote c'' = denote (appR c' X)) ->
  WLoc f.
Proof.
  intros Hm Hl c c' k H X. destruct (Hl c c' k X H) as (c'' & E1 & E2).
  rewrite <- E2. exact (Hm _ _ _ E1).
Qed.
Definition len1 (R : list run) : bool := match R with _ :: _ => true | [] => false end.
Lemma len1_ne R : len1 R = true -> R <> [].
Proof. destruct R; cbn; congruence. Qed.
Lemma pushn_app' b n R X : len1 R = true -> pushn b n (R ++ X) = pushn b n R ++ X.
Proof. intro H. apply pushn_app, len1_ne, H. Qed.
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
  destruct (sym_list_eqb _ _); [|discriminate].
  destruct (lin3s4_iter.itl _ _ _ _ _ _) as [[[Zz T''] kk] u].
  destruct (Nat.leb 1 kk); [|discriminate].
  injection H as <- <-. rewrite lm_out_app, pushn_app' by exact Hg. reflexivity.
Qed.
Lemma try_sweep3F_sound : MSound try_sweep3F.
Proof. intros c c' k. rewrite try_sweep3F_eq. apply lin3s4_sweep3.try_sweep3_sound. Qed.
Lemma try_L0B_sound : MSound lin3s2_level0.try_L0B.
Proof.
  intros c c' k H. apply lin3s2_level0.try_L0_sound. unfold lin3s2_level0.try_L0. rewrite H. reflexivity.
Qed.
Lemma try_L0A_sound : MSound lin3s2_level0.try_L0A.
Proof.
  intros c c' k. destruct c as [[[q LL] s] RR]. destruct q, s; cbn [lin3s2_level0.try_L0A]; try discriminate.
  destruct (runs_eqb LL lin3s2_level0.LL0) eqn:EL; [|discriminate].
  apply runs_eqb_eq in EL. subst LL.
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
  destruct (runs_eqb LL lin3s2_level0.LL0); [|discriminate].
  destruct (strip lin3s2_level0.preB RR) as [[|[[] g] Rr]|] eqn:E; try discriminate.
  rewrite (strip_app _ _ _ X E). cbv beta iota delta [app]. destruct (_ <=? g)%N; [|discriminate].
  injection H as <- <-. eexists. split; [reflexivity|]. apply denote_R, pushm_app_den.
Qed.
Theorem L0A_wloc : WLoc lin3s2_level0.try_L0A.
Proof.
  apply (wloc_of _ _ try_L0A_sound). intros c c' k X H. destruct c as [[[q LL] s] RR].
  destruct q, s; redM lin3s2_level0.try_L0A; try discriminate.
  destruct (runs_eqb LL lin3s2_level0.LL0); [|discriminate].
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
  destruct (runs_eqb LL lin3s2_level0.LL0); [|discriminate].
  destruct (strip lin3s2_ax.AXloc RR) as [[|[[] g] Rr]|] eqn:E; try discriminate.
  rewrite (strip_app _ _ _ X E). cbv beta iota delta [app]. destruct (_ <=? g)%N; [|discriminate].
  injection H as <- <-. eexists. split; [reflexivity|]. apply denote_R, pushm_app_den.
Qed.
End lin3e4_loc.

Module lin3e25_win5.
(* Each instruction works for every continuation of the right tape. *)
Import lin3r_rules lin3b2_rle lin3b2_sim lin3s11_tape lin3e4_loc lin3s4_sim.
Definition instruction := { f : mac | WLoc f }.
Fixpoint wrunG (sc : list instruction) (c : rcfg) : option rcfg :=
  match sc with
  | [] => Some c
  | j :: sc' => match proj1_sig j c with Some (c', _) => wrunG sc' c' | None => None end
  end.
Lemma wrunG_sound sc : forall c c', wrunG sc c = Some c' ->
  forall X, denote (appR c X) -[tm]->* denote (appR c' X).
Proof.
  induction sc as [|j sc IH]; intros c c' H X; cbn [wrunG] in H.
  - injection H as <-. apply evstep_refl.
  - destruct (proj1_sig j c) as [[c1 k1]|] eqn:E; [|discriminate].
    destruct (proj2_sig j c c1 k1 E X) as (t & _ & Ht).
    eapply evstep_trans; [apply multistep_evstep_iff; exists t; exact Ht | exact (IH _ _ H X)].
Qed.

Definition padded W g n := W ++ (S0,g) :: repeat (S0,0%N) n.
Lemma den_padded W g n h X :
  den (padded W g n ++ (S0,h) :: X) 0inf = den (W ++ (S0,(g+h)%N) :: X) 0inf.
Proof.
  unfold padded. rewrite <- app_assoc, !den_app. cbn [app den].
  induction n; [|exact IHn]. cbn [repeat app den].
  rewrite N2Nat.inj_add, app_lpow_add. reflexivity.
Qed.
Lemma window_run sc n g q LL s W q' L' s' W' g' :
  wrunG sc (q, LL, s, padded W g 2) = Some (q', L', s', padded W' g' n) ->
  forall G X, (g <= G)%N ->
  denote (q, LL, s, W ++ (S0, G) :: X) -[tm]->* denote (q', L', s', W' ++ (S0, (g' + (G - g))%N) :: X).
Proof.
  intros E G X HG. pose proof (wrunG_sound sc _ _ E ((S0, (G - g)%N) :: X)) as R.
  cbn [appR] in R. rewrite !denote_eq, !den_padded in R.
  replace (g + (G - g))%N with G in R by lia. rewrite !denote_eq. exact R.
Qed.
End lin3e25_win5.

Module lin3e11_left.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_sim.
Lemma LB_ev a b k : LB a b k -> a -[tm]->* b.
Proof. intros (t & _ & R). apply multistep_evstep_iff. exists t. exact R. Qed.
Lemma phiW_O q s : fst (lin3e1b_fastphi2.phiFNW2 (FO q t1) s) = phiO q (N.to_nat s).
Proof.
  rewrite lin3e1b_fastphi2.phiFNW2_eq. pose proof (phiFN_eq (FO q t1) (N.to_nat s)) as E.
  rewrite N2Nat.id in E. rewrite E. reflexivity.
Qed.
End lin3e11_left.

Module lin3s17_cross.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_ltape lin3e11_left.
Local Open Scope N_scope.
Definition crossRes : Type := (nat * list run * N * N * N * list run)%type.
Definition canonArrS (x : lscfg) : option (nat * N * N * N * list run * list run * list titem) :=
  match x with
  | ((c, Z), []) =>
    match mklmvS c with
    | Some v =>
      match vdec v, vR v with
      | Some (FO q t1, s), (S0, G) :: Rt =>
        if (tail_eqb (vT v) t1 && list_nat_eqb (vDg v) (fst (lin3e1b_fastphi2.phiFNW2 (FO q t1) s)))%bool
        then Some (q, s, vn v, G, vL0 v, Rt, Z) else None
      | _, _ => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma canonArrS_den x q s n G L0 Rt Z : canonArrS x = Some (q, s, n, G, L0, Rt, Z) ->
  sdenL x = cfgR (den L0 0inf) (N.to_nat n) (enc (phiO q (N.to_nat s)))
                 (tc t1 *> [S0]^^(N.to_nat G) *> den Rt (den (matI Z) 0inf)).
Proof.
  unfold canonArrS. destruct x as [[c Z0] ZL]. destruct ZL as [|zl ZL]; [|discriminate].
  destruct (mklmvS c) as [v|] eqn:E; [|discriminate].
  destruct (mklmvS_spec _ _ E) as [E0 EX]. specialize (EX (matI Z0)).
  pose proof (mklmv_den _ _ EX) as [D _].
  destruct (mklmv_inv _ _ E0) as (LL & RR & n0 & L00 & Dg & T & R' & -> & E1 & E2 & E3 & ->).
  cbn [vapp mkv vdec vR vT vDg vn vL0 vX] in *.
  destruct (decodeW Dg T) as [[[P0 T0|P0 T0|P0|P0] s0]|]; try discriminate.
  destruct T0; try discriminate. destruct R' as [|[[] G0] R0]; try discriminate.
  destruct (tail_eqb T t1 && _)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [ET ED]. apply tail_eqb_eq in ET. apply list_nat_eqb_eq in ED. subst T.
  intro H. injection H as <- <- <- <- <- <- <-.
  rewrite sdenL_nil. cbn [sden]. rewrite D, ED, phiW_O. cbn [app den]. rewrite den_app. reflexivity.
Qed.
Definition outCfg (P : nat) (L : list run) (s n G : N) (R : list run) (Z : list titem) : lscfg :=
  ((lm_out L n (enc (fst (lin3e1b_fastphi2.phiFNW2 (FO (S P) t1) s))) t1 ((S0, G) :: R), Z), []).
Lemma outCfg_den P L s n G R Z :
  sdenL (outCfg P L s n G R Z) =
  cfgR (den L 0inf) (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> den R (den (matI Z) 0inf)).
Proof.
  unfold outCfg. rewrite sdenL_nil. cbn [sden]. rewrite lm_out_app, lm_out_den, phiW_O. cbn [app den].
  rewrite den_app. reflexivity.
Qed.
End lin3s17_cross.

Module lin3s17_fast.
Import lin3r_rules lin3t_round lin3b1_jump lin3b2_rle lin3s7_blk lin3e9_unit lin3e9_inv lin3e15_psi lin3e15_ucls.
Local Open Scope N_scope.
Definition idxF (E : Z) (cu cv : N) (len : nat) : N := Z.to_N (E + Z.of_N (cu + cv) + 2 * Z.of_nat len) / 3.
Lemma idxF_ok w E cu cv : okG w -> Ev w = E -> cellsW w = cu + cv -> idx w = idxF E cu cv (length w).
Proof.
  intros Hok HE Hc. destruct (okG_blk w Hok) as (Hf & _).
  pose proof (idx3 w Hf) as H3. rewrite HE, Hc in H3. unfold idxF. rewrite <- H3.
  replace (Z.to_N (3 * Z.of_N (idx w))) with (idx w * 3) by lia.
  rewrite N.div_mul by lia. reflexivity.
Qed.
Definition YhOf (A : Z) (P : nat) (r : N) (hb : bool) : Z :=
  (A - 4 * Z.of_N (r / 4) - (if hb then 4 ^ Z.of_nat (S P) else 0))%Z.
Definition exSf (c : ucl) (P : nat) (Yh : Z) (cu : N) (hb : bool) : N :=
  stOf (S P) hb (idxF (4 * Yh + uAl c) cu (cellsW (uvo c)) (S P)).
Definition exNf (c : ucl) (P : nat) (Yh : Z) (cu : N) (hb : bool) : N :=
  3 * (scN P - stOf P hb (idxF Yh cu (cellsW (uvi c)) P)) + 2 + udc c.
Lemma exit_fast c P r u hb : uOK c = true -> LandW c P r u hb ->
  exSG c P u hb = exSf c P (YhOf (AP P) P r hb) (cellsW u) hb /\
  exNG c P u hb = exNf c P (YhOf (AP P) P r hb) (cellsW u) hb.
Proof.
  intros Hok (Hm4 & Hlo & Hnu & Hlen & Hk1 & Hk2 & HY).
  unfold uOK in Hok.
  apply andb_prop in Hok as [Hk0 _]. apply andb_prop in Hk0 as [Hk0 _]. apply andb_prop in Hk0 as [Hk0 _].
  apply andb_prop in Hk0 as [Hk0 _]. apply andb_prop in Hk0 as [_ Hl2]. apply Nat.eqb_eq in Hl2.
  assert (EY : Ev (u ++ uvi c) = YhOf (AP P) P r hb).
  { unfold YhOf. unfold Y1 in HY. destruct hb; lia. }
  assert (Elo : length (u ++ uvo c) = S P) by (rewrite length_app in *; lia).
  assert (EV : Ev (u ++ uvo c) = (4 * YhOf (AP P) P r hb + uAl c)%Z).
  { rewrite <- EY. rewrite !(Ev_app u _ Hnu). unfold uAl. rewrite Hl2, Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. }
  unfold exSG, exNG, slG, exSf, exNf.
  rewrite (idxF_ok (u ++ uvo c) _ (cellsW u) (cellsW (uvo c)) Hk2 EV (cellsW_app' _ _)), Elo.
  rewrite (idxF_ok (u ++ uvi c) _ (cellsW u) (cellsW (uvi c)) Hk1 EY (cellsW_app' _ _)), Hlen.
  split; reflexivity.
Qed.
Definition kapF (P : nat) : N := cellsW (lin3e1b_fastphi2.blkW2 P (lin3e0_fastphi.LpF P - 3)).
Lemma kapF_eq P : kapF P = kap P.
Proof. unfold kapF, kap. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_eq, lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Definition APf (P : nat) : Z := (6 * Z.of_N (lin3e0_fastphi.LpF P) - 8 - 2 * Z.of_nat P - Z.of_N (kapF P))%Z.
Lemma APf_eq P : (1 <= P)%nat -> APf P = AP P.
Proof. intro HP. unfold APf. rewrite lin3e0_fastphi.LpF_eq, kapF_eq, (AP_closed P HP). reflexivity. Qed.
Definition KUf (P : nat) : Z := (24 * Z.of_N (lin3e0_fastphi.LpF P) - 6 * Z.of_nat P + 2 - 3 * Z.of_N (kapF P))%Z.
Lemma KUf_eq P : (1 <= P)%nat -> KUf P = KR P.
Proof. intro HP. unfold KUf. rewrite lin3e0_fastphi.LpF_eq, kapF_eq. exact (proj2 (KUc_ok P HP)). Qed.
Definition bOfF (q : nat) (s : N) : N :=
  lin3s10_core.usedFNC (FO q t1) s s + N.of_nat (lin3s6_fdesc.usedEndF6 q t1) + N.of_nat (cQ q).
Lemma bOfF_eq q s : bOfF q s = bOf q s.
Proof. unfold bOfF, bOf. rewrite lin3s10_core.usedFNC_eq, lin3s6_fdesc.usedEndF6_eq. reflexivity. Qed.
Definition hasMarker (R : list run) : bool :=
  match R with (S1, m) :: (S0, G2) :: _ => (m =? 6) && (4096 <=? G2) | _ => false end.
End lin3s17_fast.

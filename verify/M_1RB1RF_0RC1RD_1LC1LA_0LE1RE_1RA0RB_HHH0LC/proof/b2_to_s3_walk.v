(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith ZArith Lia.
From L3 Require lin3k_phi.
From L3 Require Import r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3w_wipe.
Import lin3r_rules lin3r_round lin3t_round.
Lemma c_wipe1 : forall l r, l <* [1] {{C}}> [1] *> r -[tm]->* l {{C}}> [1;0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma lpow1_snoc m (l : side) : l <* [1]^^(S m) = (l <* [1]) <* [1]^^m.
Proof.
  change (l <* [1]^^(S m)) with ([1]^^(S m) *> l).
  change ((l <* [1]) <* [1]^^m) with ([1]^^m *> [1] *> l).
  rewrite <- Str_app_assoc, lpow_shift. reflexivity.
Qed.
Theorem wipe m : forall l r,
  l <* [1]^^m {{C}}> [1] *> r -[tm]->* l {{C}}> [1] *> [0]^^m *> r.
Proof.
  induction m as [|m IH]; intros l r.
  - apply evstep_refl.
  - rewrite lpow1_snoc. eapply evstep_trans.
    + apply (IH (l <* [1]) r).
    + replace ([1] *> [0]^^(S m) *> r) with ([1;0] *> [0]^^m *> r).
      * apply (c_wipe1 l ([0]^^m *> r)).
      * reflexivity.
Qed.
Lemma c_chain1 : forall l r, l <* [0] {{C}}> [0] *> r -[tm]->* l {{C}}> [0;1] *> r.
Proof. intros l r. es' & l r. Qed.
Theorem chain m : forall l r,
  l <* [0]^^m {{C}}> [0] *> r -[tm]->* l {{C}}> [0] *> [1]^^m *> r.
Proof.
  induction m as [|m IH]; intros l r.
  - apply evstep_refl.
  - eapply evstep_trans with (c' := [0]^^m *> l {{C}}> [0;1] *> r).
    + apply (c_chain1 ([0]^^m *> l) r).
    + replace ([1]^^(S m) *> r) with ([1]^^m *> [1] *> r)
        by (rewrite <- Str_app_assoc, lpow_shift; reflexivity).
      apply (IH l ([1] *> r)).
Qed.
Definition startsPO' (W : list rt) : bool := match W with Tp :: _ | T1 :: _ => true | _ => false end.
Lemma rs_tl0r X r : startsPO' X = true -> rs X r = 0 >> rs (tl0 X) r.
Proof. destruct X as [|[] X]; cbn; intro H; try discriminate; reflexivity. Qed.
Lemma starts_sPO W : startsPO' W = true -> lin3t_round.sPO W.
Proof. destruct W as [|[] W]; try discriminate; intro; exists W; auto. Qed.
Lemma walk_fold K W : Forall (le 2) K -> nz W = true ->
  walk K W = Some (fold_left (fun W t => wstep t W) K W).
Proof.
  intro HK. revert W. induction HK as [|t K Ht HK IH]; intros W HW; [reflexivity|].
  cbn [walk fold_left]. rewrite HW, (proj2 (Nat.leb_le _ _) Ht).
  apply IH. unfold wstep. destruct (t - 2); reflexivity.
Qed.
(* If W starts with Tp or T1 and every token is at least two, the walk finishes. *)
Lemma walk_all K W l r : Forall (le 2) K -> startsPO' W = true ->
  CHr l K W r -[tm]->* CHr l [] (fold_left (fun W t => wstep t W) K W) r.
Proof.
  intros HK HW. apply starts_sPO in HW.
  apply lin3t_round.walk_soundr; [|exact HW].
  apply walk_fold; [exact HK|apply lin3t_round.sPO_nz; exact HW].
Qed.
Lemma ls_append l (K1 K2 : list nat) : ls l (K1 ++ K2) = ls (ls l K2) K1.
Proof. induction K1 as [|t K1 IH]; [reflexivity|]. cbn [app ls]. rewrite IH. reflexivity. Qed.
Theorem resume_parent l0 np Kp Ktop W r :
  Forall (le 2) Ktop -> Forall (le 2) Kp -> startsPO' W = true ->
  CHr l0 (Ktop ++ Kp ++ [O; np]) W r -[tm]->*
    cfgR l0 np (fold_left (fun W t => wstep t W) (Ktop ++ Kp) W) r.
Proof.
  intros HK HP HW. unfold CHr. rewrite app_assoc, ls_append.
  apply walk_all; [apply Forall_app; split; assumption|exact HW].
Qed.
End lin3w_wipe.

Module lin3b2_rle.
Import lin3r_rules lin3w_wipe.
Definition run := (Sym * N)%type.
Fixpoint den (LL : list run) (r : side) : side :=
  match LL with [] => r | (b, n) :: L' => [b]^^(N.to_nat n) *> den L' r end.
Definition rcfg := (Q * list run * Sym * list run)%type.
Definition denote (c : rcfg) : Q * tape :=
  let '(q, LL, s, RR) := c in (q, (den LL 0inf, s, den RR 0inf)).
Lemma sym_eqb_true a b : sym_eqb a b = true -> a = b.
Proof. destruct (sym_eqb_spec a b); congruence. Qed.
Lemma zeros_inf m : [0]^^m *> 0inf = 0inf.
Proof.
  induction m as [|m IH]; [reflexivity|].
  cbn [lpow app Str_app]. rewrite IH. symmetry. apply const_unfold.
Qed.
Lemma lpow_S_cons (b : Sym) m (r : side) : [b]^^(S m) *> r = b >> [b]^^m *> r.
Proof. reflexivity. Qed.
(* A bare end continues with zeros. At a cut, the same move must
   work for every continuation and stop if it would read past the cut. *)
Inductive tapeEdge := BlankEnd | OpenEnd.
Definition edgeTail (e : tapeEdge) (r : side) := match e with BlankEnd => 0inf | OpenEnd => r end.
Definition denoteAt (c : rcfg) (l r : side) : Q * tape :=
  let '(q, LL, s, RR) := c in (q, (den LL l, s, den RR r)).
Definition pushAt (e : tapeEdge) (b : Sym) (n : N) (LL : list run) : list run :=
  match n with
  | N0 => LL
  | _ =>
    match LL with
    | [] => match e, b with BlankEnd, S0 => [] | _, _ => [(b,n)] end
    | (b', k) :: L' => if sym_eqb b b' then (b', (n + k)%N) :: L' else (b, n) :: LL
    end
  end.
Lemma pushAt_den e b n LL r :
  den (pushAt e b n LL) (edgeTail e r) = [b]^^(N.to_nat n) *> den LL (edgeTail e r).
Proof.
  destruct n as [|p]; [reflexivity|]. unfold pushAt. destruct LL as [|[b' k] L'].
  - destruct e, b; try reflexivity. symmetry. apply zeros_inf.
  - destruct (sym_eqb b b') eqn:E; [|reflexivity]. apply sym_eqb_true in E. subst b'.
    cbn [den]. rewrite N2Nat.inj_add, lpow_add, Str_app_assoc. reflexivity.
Qed.
Definition pushm := pushAt OpenEnd.
Lemma pushm_den b n LL r : den (pushm b n LL) r = [b]^^(N.to_nat n) *> den LL r.
Proof. exact (pushAt_den OpenEnd b n LL r). Qed.
Fixpoint popAt (e : tapeEdge) (LL : list run) : option (Sym * list run) :=
  match LL with
  | [] => match e with BlankEnd => Some (S0, []) | OpenEnd => None end
  | (b, N0) :: L' => popAt e L'
  | (b, Npos xH) :: L' => Some (b, L')
  | (b, Npos p) :: L' => Some (b, (b, Npos (Pos.pred p)) :: L')
  end.
Lemma to_nat_pred p : p <> xH -> N.to_nat (Npos p) = S (N.to_nat (Npos (Pos.pred p))).
Proof.
  intro H. cbn [N.to_nat]. pose proof (Pos.succ_pred p H) as E.
  rewrite <- E at 1. rewrite Pos2Nat.inj_succ. reflexivity.
Qed.
Lemma popAt_den e LL b L' l : popAt e LL = Some (b, L') ->
  den LL (edgeTail e l) = b >> den L' (edgeTail e l).
Proof.
  revert b L'. induction LL as [|[a [|p]] LL IH]; intros b L' H; cbn [popAt] in H.
  - destruct e; [|discriminate]. injection H as <- <-. apply const_unfold.
  - apply IH. exact H.
  - destruct p as [p|p|]; injection H as <- <-; cbn [den].
    + rewrite <- lpow_S_cons, (to_nat_pred p~1) by discriminate. reflexivity.
    + rewrite <- lpow_S_cons, (to_nat_pred p~0) by discriminate. reflexivity.
    + reflexivity.
Qed.
Definition stepAt (a b : tapeEdge) (c : rcfg) : option rcfg :=
  let '(q, LL, s, RR) := c in
  match tm (q, s) with
  | None => None
  | Some (s', L, q') =>
    match popAt a LL with Some (h, L') => Some (q', L', h, pushAt b s' 1 RR) | None => None end
  | Some (s', R, q') =>
    match popAt b RR with Some (h, R') => Some (q', pushAt a s' 1 LL, h, R') | None => None end
  end.
Definition viewAt a b c l r := denoteAt c (edgeTail a l) (edgeTail b r).
Lemma stepAt_sound a b c d l r : stepAt a b c = Some d ->
  viewAt a b c l r -[tm]-> viewAt a b d l r.
Proof.
  destruct c as [[[q LL] s] RR]. unfold stepAt, viewAt.
  destruct (tm (q, s)) as [[[s' []] q']|] eqn:T; [| |discriminate].
  - destruct (popAt a LL) as [[h L']|] eqn:P; [|discriminate].
    intro H. replace d with (q', L', h, pushAt b s' 1 RR) by congruence.
    cbn [denoteAt]. rewrite pushAt_den, (popAt_den _ _ _ _ l P).
    exact (step_left (l := h >> den L' (edgeTail a l)) (r := den RR (edgeTail b r)) T).
  - destruct (popAt b RR) as [[h R']|] eqn:P; [|discriminate].
    intro H. replace d with (q', pushAt a s' 1 LL, h, R') by congruence.
    cbn [denoteAt]. rewrite pushAt_den, (popAt_den _ _ _ _ r P).
    exact (step_right (l := den LL (edgeTail a l)) (r := h >> den R' (edgeTail b r)) T).
Qed.
Definition macroAt (a b : tapeEdge) (c : rcfg) : option rcfg :=
  match c with
  | (C, (S1, Npos p) :: L', S1, RR) => Some (C, L', S1, pushAt b S0 (Npos p) RR)
  | (C, (S0, Npos p) :: L', S0, RR) => Some (C, L', S0, pushAt b S1 (Npos p) RR)
  | _ => stepAt a b c
  end.
Lemma Some_inj {X} (a b : X) : Some a = Some b -> a = b.
Proof. congruence. Qed.
Lemma Some_pair_inj {X Y} (a a' : X) (b b' : Y) : Some (a, b) = Some (a', b') -> a = a' /\ b = b'.
Proof. intro H. injection H. auto. Qed.
Lemma macroAt_sound a b c d l r : macroAt a b c = Some d -> viewAt a b c l r -[tm]->* viewAt a b d l r.
Proof.
  assert (Step : stepAt a b c = Some d -> viewAt a b c l r -[tm]->* viewAt a b d l r).
  { intro E. eapply evstep_step; [exact (stepAt_sound _ _ _ _ _ _ E)|apply evstep_refl]. }
  destruct c as [[[q LL] s] RR]. destruct q, s; try exact Step.
  - destruct LL as [|[[] [|p]] LL]; try exact Step.
    intro H. apply Some_inj in H as <-. cbn [viewAt denoteAt den]. rewrite pushAt_den.
    apply (chain (N.to_nat (Npos p)) (den LL (edgeTail a l)) (den RR (edgeTail b r))).
  - destruct LL as [|[[] [|p]] LL]; try exact Step.
    intro H. apply Some_inj in H as <-. cbn [viewAt denoteAt den]. rewrite pushAt_den.
    apply (wipe (N.to_nat (Npos p)) (den LL (edgeTail a l)) (den RR (edgeTail b r))).
Qed.
Definition rc0 : rcfg := (A, [], S0, []).
Lemma denote_rc0 : denote rc0 = c0.
Proof. reflexivity. Qed.
End lin3b2_rle.

Module lin3c3_cells.
Import lin3r_rules.
Lemma c_m1 : forall l r, l <* <[1;0] {{B}}> [1;0;1;1;1;1;1;1;0;0;0;0] *> r -[tm]->*
                         l {{C}}> [1;0;0;0;1;1;1;1;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
End lin3c3_cells.

Module lin3g_lang2.
Import lin3r_round.
Fixpoint bodyA (w : list rt) : bool :=
  match w with
  | [] => true
  | T0 :: w' => bodyA w'
  | T1 :: w' => bodyA w'
  | Tp :: w' => match w' with [] => false | _ => bodyA w' end
  end.
Lemma bodyA_rep m w : bodyA w = true -> bodyA (repeat Tp m ++ T1 :: w) = true.
Proof. induction m as [|m IH]; intro H; [exact H|]. cbn [repeat app bodyA]. destruct m; exact (IH H). Qed.
End lin3g_lang2.

Module lin3c3_marker.
Import lin3r_rules lin3r_round lin3t_round lin3t_count lin3c3_cells.
Definition mk6 : list Sym := [1;1;1;1;1;1].
Lemma rs_dt d r : rs (lin3k_phi.dt d) r = [0]^^d *> [1;1;1] *> r.
Proof.
  destruct d as [|k]; [reflexivity|]. cbn [lin3k_phi.dt]. rewrite rs_repP. cbn [rs rc].
  change ([0;1;1;1] *> r) with (0 >> [1;1;1] *> r). rewrite zeros_snoc. reflexivity.
Qed.
Definition idw (T : tailT) (g : nat) : option (list rt * tailT) :=
  match T, g with
  | tE, _ => Some (lin3k_phi.dt g ++ [T0], tE)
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
  - rewrite rs_app, rs_dt. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
Lemma zeros_r m (r : side) : [0]^^m *> [0] *> r = [0]^^(S m) *> r.
Proof. change ([0] *> r) with (0 >> r). rewrite zeros_snoc. reflexivity. Qed.
Lemma ep_t1_g1 l m K r :
  CBr l (S m :: K) [] ([1;0] *> mk6 *> [0;0;0;0] *> r) -[tm]->*
  CHr l K (repeat Tp (S m) ++ [T1; T0; T0]) ([1] *> r).
Proof.
  unfold CBr, CHr. cbn [ls rs].
  eapply evstep_trans; [apply (c_m1 (ls l K <* [1]^^m) r)|].
  eapply evstep_trans; [apply desc|].
  rewrite rs_repP. cbn [rs rc]. rewrite <- zeros_r. cbn [Str_app]. apply evstep_refl.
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
(* Each finite entry of v2W gives both a machine run and the
   leading symbol needed to continue the walk. *)
Lemma ep_v2 T g W0 T' c Y l K r : v2W T g = Some (W0, T', c) -> walk K W0 = Some Y ->
  CBr l K [] (tc T *> [0]^^g *> mk6 *> [0]^^c *> r) -[tm]->* CHr l [] Y (tc T' *> r).
Proof.
  intros H Hw. destruct T; destruct g as [|[|[|[|g]]]]; try discriminate;
    cbn [v2W] in H; inversion H; subst.
  all: eapply evstep_trans; [|apply (walk_soundr _ _ _ _ _ Hw); eexists; right; reflexivity].
  all: unfold CBr, CHr; set (L := ls l K);
    cbv [rs repeat app rc tc lpow mk6 Str_app]; es' & L r.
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
        eapply evstep_trans; [apply st_merge1|].
        apply (st_turn1 l (3 :: 3 :: S s :: K') 0 r).
      *
        apply omap3_inv in H as [Hw [-> ->]].
        eapply evstep_trans; [|apply (walk_soundr _ _ _ _ _ Hw (rep_sPO _ _))].
        eapply evstep_trans; [apply (st_turn1 l K' m (mk6 *> r))|].
        unfold CHr, mk6. rewrite !rs_app. cbn [rs rc tc Str_app]. apply evstep_refl.
    +
      destruct K as [|[|[|[|m]]] K']; try discriminate. destruct K' as [|s K']; try discriminate.
      apply omap3_inv in H as [Hw [-> ->]].
      eapply evstep_trans; [|apply (walk_soundr _ _ _ _ _ Hw (rep_sPO _ _))].
      eapply evstep_trans; [apply st_merge1|].
      apply (ep_t1_g1 l 2 (S s :: K') r).
  -
    destruct (v2W t11 g) as [[[W0 T0'] c0]|] eqn:Hv; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
    exact (ep_v2 _ _ _ _ _ _ l K r Hv Hw).
  -
    destruct (v2W t011 g) as [[[W0 T0'] c0]|] eqn:Hv; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
    exact (ep_v2 _ _ _ _ _ _ l K r Hv Hw).
  -
    destruct K as [|[|[|[|m]]] K']; try discriminate. destruct K' as [|s K']; try discriminate.
    destruct (v2W t11 g) as [[[W0 T0'] c0]|] eqn:Hv; try discriminate. apply omap3_inv in H as [Hw [-> ->]].
    change (tc t0011 *> [0]^^g *> mk6 *> [0]^^c0 *> r) with ([0;0] *> (tc t11 *> [0]^^g *> mk6 *> [0]^^c0 *> r)).
    eapply evstep_trans; [apply st_merge_end|].
    exact (ep_v2 _ _ _ _ _ _ l _ r Hv Hw).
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
Lemma end_stack W K : sweepE [3] W = End K -> Forall (le 2) K.
Proof.
  intro H. destruct (sweepE_q_end (0%Z, 1%Z) W [3] K ltac:(repeat constructor) H) as [_ HF]. exact HF.
Qed.
Lemma sweepE_app W K K' Z : sweepE K W = End K' -> sweepE K (W ++ Z) = sweepE K' Z.
Proof.
  intro E. assert (H : swept (fun L X => sweepE K (W ++ Z) = sweepE L (X ++ Z)) (sweepE K W)).
  { apply sweepE_preserves.
    1-3: intros L X H; exact H.
    - intros L s X [Y [->| ->]] H; exact H.
    - reflexivity. }
  rewrite E in H. exact H.
Qed.
Theorem mcontact_t1_g2 W K : sweepE [3] W = End K ->
  mcontact (Tp :: T1 :: W) t1 2 = roundT (Tp :: T1 :: W ++ [Tp; T1; T0]) t1.
Proof.
  intro Hs. pose proof (end_stack W K Hs) as HF. cbv [mcontact roundT rest]. rewrite Hs, (sweepE_app W [3] K _ Hs).
  destruct K as [|t K]; [reflexivity|]. inversion HF as [|? ? Ht HF']; subst.
  destruct t as [|[|[|m]]]; try lia.
  - destruct K as [|s K]; reflexivity.
  - cbn [mend sweepE Nat.leb]. replace (S (S (S m)) - 3) with m by lia. cbn [app].
    destruct (walk K _); reflexivity.
Qed.
Definition dq1 (g : nat) : Z := match g with O => -3 | S O => 18 | 2%nat => -9 | _ => 12 end.
End lin3c3_marker.

Module lin3w_cells.
Import lin3r_rules.
Lemma c_ovf_pp : forall l r, l <* <[0;0] {{C}}> [1;0;0;0;0] *> r -[tm]->+ l <* <[1] {{C}}> [1;0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_death_100_e : forall l r, l <* <[1;1;0;0] {{C}}> [1;0;0;1;1;1;1;1;1;1;1;1;0;0;0;0] *> r -[tm]->+ l {{C}}> [1;0;0;0;0;0;1;1;1;1;1;1;0;1;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_death_100_1 : forall l r, l <* <[1;1;0;0] {{C}}> [1;0;0;1;1;1;1;1;1;1;1;1;1;0;0;0;0] *> r -[tm]->+ l {{C}}> [1;0;0;0;0;0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
End lin3w_cells.

Module lin3w_episodes.
Import lin3r_rules lin3r_round lin3t_round lin3w_cells lin3w_wipe.
Lemma rs_rep_nil m r : rs (repeat Tp m) r = [0]^^m *> r.
Proof. rewrite <- (app_nil_r (repeat Tp m)), rs_repP. reflexivity. Qed.
Theorem ovf_pp_wipe l K n Y' r :
  cfgR (ls l K) n (Tp :: Tp :: T1 :: Y') r -[tm]->+ CHr l K (repeat Tp (S n)) ([1;1;1;1;1;1;1] *> rs Y' r).
Proof.
  unfold cfgR, CHr, base. cbn [ls rs rc].
  eapply progress_evstep_trans.
  - apply (c_ovf_pp ([1]^^n *> ls l K) ([1;1;1] *> rs Y' r)).
  - change ([1] *> [1]^^n *> ls l K) with (ls l K <* [1]^^(S n)).
    eapply evstep_trans.
    + apply (wipe (S n) (ls l K) ([0;1;1;1;1] *> [1;1;1] *> rs Y' r)).
    + rewrite rs_rep_nil.
      replace ([1] *> [0]^^(S n) *> [0;1;1;1;1] *> [1;1;1] *> rs Y' r)
        with ([1;0] *> [0]^^(S n) *> [1;1;1;1;1;1;1] *> rs Y' r)
        by (change ([0;1;1;1;1] *> [1;1;1] *> rs Y' r) with (0 >> [1;1;1;1;1;1;1] *> rs Y' r);
            rewrite lin3r_round.zeros_snoc; reflexivity).
      apply evstep_refl.
Qed.
Lemma death_generic l K n IN D r :
  (forall l' r', l' <* <[1;1;0;0] {{C}}> IN *> r' -[tm]->+ l' {{C}}> ([1;0;0;0;0;0] ++ D) *> r') ->
  ls l K <* [1]^^(2 + n) <* [0;0] {{C}}> IN *> r -[tm]->+ CHr l K (repeat Tp (4 + n)) (D *> r).
Proof.
  intro Hc. eapply progress_evstep_trans.
  - apply (Hc ([1]^^n *> ls l K) r).
  - eapply evstep_trans.
    + apply (wipe n (ls l K) ([0;0;0;0;0] *> D *> r)).
    + unfold CHr. rewrite rs_rep_nil.
      replace ([1] *> [0]^^n *> [0;0;0;0;0] *> D *> r) with ([1;0] *> [0]^^(4 + n) *> D *> r).
      * apply evstep_refl.
      * change ([0;0;0;0;0] *> D *> r) with (0 >> 0 >> 0 >> 0 >> 0 >> D *> r).
        rewrite !lin3r_round.zeros_snoc. reflexivity.
Qed.
Theorem death_100_e l K n r : cfgR (ls l K) (2 + n) [T1;T0;T0] ([0;0;0;0] *> r) -[tm]->+
  CHr l K (repeat Tp (4 + n)) ([1;1;1;1;1;1;0;1;1;1;1;1;1;1] *> r).
Proof. exact (death_generic l K n [1;0;0;1;1;1;1;1;1;1;1;1;0;0;0;0] [1;1;1;1;1;1;0;1;1;1;1;1;1;1] r (fun l' r' => c_death_100_e l' r')). Qed.
Theorem death_100_1 l K n r : cfgR (ls l K) (2 + n) [T1;T0;T0] ([1;0;0;0;0] *> r) -[tm]->+
  CHr l K (repeat Tp (4 + n)) ([1;1;1;1;1;1;1;1;1;1;1;1;0;1;1] *> r).
Proof. exact (death_generic l K n [1;0;0;1;1;1;1;1;1;1;1;1;1;0;0;0;0] [1;1;1;1;1;1;1;1;1;1;1;1;0;1;1] r (fun l' r' => c_death_100_1 l' r')). Qed.
Definition XP : list rt := [Tp;T1;T0;T1;T0;T1;T1;T1;T0;T0;T1;T0;T0;T0;T1;T0;T1;T1;T1;T1;T0;Tp;T1;T1;T0;T1;Tp;T1;T1;Tp;T1;T0;T0].
Lemma leftend_plain r :
  (C, (0inf, S1, [S0]^^220 *> r)) -[tm]->+
  lin3t_round.cfgR 0inf 156 XP ([S1] *> r).
Proof.
  unfold lin3t_round.cfgR, lin3t_round.CHr, base, XP.
  cbn [ls rs rc lpow Str_app app]. es' & r.
Qed.
Definition fw (K : list nat) (W : list rt) := fold_left (fun W t => wstep t W) K W.
End lin3w_episodes.

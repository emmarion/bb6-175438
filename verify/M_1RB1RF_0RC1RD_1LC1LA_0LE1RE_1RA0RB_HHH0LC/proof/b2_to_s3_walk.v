(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith ZArith Lia.
From BusyCoq Require BB62 Eqb Helper TM.
From L3 Require Import r_to_t_count.
From L3 Require lin3k_phi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3w_wipe.
Import lin3r_rules lin3r_round.
Definition CHr l K W r := ls l K {{C}}> [1;0] *> rs W r.
Definition cfgr l0 n X r := CHr (base l0 n) [] X r.
Ltac st1 := eapply multistep_S; [first [eapply step_left; reflexivity | eapply step_right; reflexivity] | cbn].
Lemma c_wipe1 : forall l r, l <* [1] {{C}}> [1] *> r -[tm]->> 3 / l {{C}}> [1;0] *> r.
Proof. intros l r. cbn. st1. st1. st1. apply multistep_0. Qed.
Lemma lpow1_snoc m (l : side) : l <* [1]^^(S m) = (l <* [1]) <* [1]^^m.
Proof.
  change (l <* [1]^^(S m)) with ([1]^^(S m) *> l).
  change ((l <* [1]) <* [1]^^m) with ([1]^^m *> [1] *> l).
  rewrite <- Str_app_assoc, lpow_shift. reflexivity.
Qed.
Theorem wipe m : forall l r,
  l <* [1]^^m {{C}}> [1] *> r -[tm]->> (3 * m) / l {{C}}> [1] *> [0]^^m *> r.
Proof.
  induction m as [|m IH]; intros l r.
  - apply multistep_0.
  - rewrite lpow1_snoc.
    replace (3 * S m) with (3 * m + 3) by lia.
    eapply multistep_trans.
    + apply (IH (l <* [1]) r).
    + replace ([1] *> [0]^^(S m) *> r) with ([1;0] *> [0]^^m *> r).
      * apply (c_wipe1 l ([0]^^m *> r)).
      * reflexivity.
Qed.
Corollary wipe_ev m l r : l <* [1]^^m {{C}}> [1] *> r -[tm]->* l {{C}}> [1] *> [0]^^m *> r.
Proof. eapply without_counter. apply wipe. Qed.
Lemma c_chain1 : forall l r, l <* [0] {{C}}> [0] *> r -[tm]->> 1 / l {{C}}> [0;1] *> r.
Proof.
  intros l r. cbn. st1. apply multistep_0.
Qed.
Theorem chain m : forall l r,
  l <* [0]^^m {{C}}> [0] *> r -[tm]->> m / l {{C}}> [0] *> [1]^^m *> r.
Proof.
  induction m as [|m IH]; intros l r.
  - apply multistep_0.
  - apply (multistep_trans tm 1 m _ ([0]^^m *> l {{C}}> [0;1] *> r)).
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
(* A stack with all tokens at least two allows the whole ordinary walk. *)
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
    cfgr l0 np (fold_left (fun W t => wstep t W) (Ktop ++ Kp) W) r.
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
Lemma denote_eq q LL s RR : denote (q, LL, s, RR) = (q, (den LL 0inf, s, den RR 0inf)).
Proof. reflexivity. Qed.
Lemma q_eqb_true a b : q_eqb a b = true -> a = b.
Proof. destruct (q_eqb_spec a b); congruence. Qed.
Lemma sym_eqb_true a b : sym_eqb a b = true -> a = b.
Proof. destruct (sym_eqb_spec a b); congruence. Qed.
Definition sym_list_eqb := Eqb.list_eqb sym_eqb.
Lemma sym_list_eqb_eq a b : sym_list_eqb a b = true -> a = b.
Proof. unfold sym_list_eqb. destruct (Eqb.list_eqb_spec _ a b sym_eqb_spec); congruence. Qed.
Definition run_eqb := Eqb.prod_eqb sym_eqb N.eqb.
Lemma run_eqb_spec (x y : run) : Bool.reflect (x = y) (run_eqb x y).
Proof. apply Eqb.prod_eqb_spec; [apply sym_eqb_spec|apply N.eqb_spec]. Qed.
Definition runs_eqb := Eqb.list_eqb run_eqb.
Lemma runs_eqb_eq a b : runs_eqb a b = true -> a = b.
Proof. unfold runs_eqb. destruct (Eqb.list_eqb_spec _ a b run_eqb_spec); congruence. Qed.
Lemma app_lpow_add (b : Sym) m k (r : side) : [b]^^m *> [b]^^k *> r = [b]^^(m + k) *> r.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.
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
    cbn [den]. rewrite N2Nat.inj_add, app_lpow_add. reflexivity.
Qed.
Definition pushn := pushAt BlankEnd.
Definition pushm := pushAt OpenEnd.
Lemma pushn_den b n LL : den (pushn b n LL) 0inf = [b]^^(N.to_nat n) *> den LL 0inf.
Proof. exact (pushAt_den BlankEnd b n LL 0inf). Qed.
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
Definition macroAt (a b : tapeEdge) (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, (S1, Npos p) :: L', S1, RR) => Some ((C, L', S1, pushAt b S0 (Npos p) RR), (3 * Npos p)%N)
  | (C, (S0, Npos p) :: L', S0, RR) => Some ((C, L', S0, pushAt b S1 (Npos p) RR), Npos p)
  | _ => option_map (fun d => (d,1%N)) (stepAt a b c)
  end.
Lemma Some_pair_inj {X Y} (a a' : X) (b b' : Y) : Some (a, b) = Some (a', b') -> a = a' /\ b = b'.
Proof. intro H. injection H. auto. Qed.
Lemma macroAt_sound a b c d n l r : macroAt a b c = Some (d, n) ->
  viewAt a b c l r -[tm]->> N.to_nat n / viewAt a b d l r.
Proof.
  assert (Step : option_map (fun x => (x,1%N)) (stepAt a b c) = Some (d,n) ->
                 viewAt a b c l r -[tm]->> N.to_nat n / viewAt a b d l r).
  { destruct (stepAt a b c) as [x|] eqn:E; [|discriminate]. intro H. injection H as <- <-.
    eapply multistep_S; [apply stepAt_sound, E|apply multistep_0]. }
  destruct c as [[[q LL] s] RR]. destruct q, s; try exact Step.
  - destruct LL as [|[[] [|p]] LL]; try exact Step.
    intro H. apply Some_pair_inj in H as [<- <-]. cbn [viewAt denoteAt den]. rewrite pushAt_den.
    apply (chain (N.to_nat (Npos p)) (den LL (edgeTail a l)) (den RR (edgeTail b r))).
  - destruct LL as [|[[] [|p]] LL]; try exact Step.
    intro H. apply Some_pair_inj in H as [<- <-]. cbn [viewAt denoteAt den]. rewrite pushAt_den, N2Nat.inj_mul.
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
Definition LangA (X : list rt) : bool := match X with Tp :: T1 :: w => bodyA w | _ => false end.
Lemma bodyA_rep m w : bodyA w = true -> bodyA (repeat Tp m ++ T1 :: w) = true.
Proof. induction m as [|m IH]; intro H; [exact H|]. cbn [repeat app bodyA]. destruct m; exact (IH H). Qed.
Lemma bodyA_tail x w : bodyA (x :: w) = true -> bodyA w = true.
Proof. destruct x; cbn [bodyA]; auto. destruct w; [discriminate | auto]. Qed.
End lin3g_lang2.

Module lin3c3_marker.
Import lin3r_rules lin3r_round lin3r_count lin3t_round lin3t_count lin3g_lang2 lin3c3_cells.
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
Lemma goodB_end W K : sweepE [3] W = End K -> goodB K.
Proof.
  intro E. assert (H : swept (fun L _ => goodB L) (sweepE [3] W)).
  { apply sweepE_preserves.
    1-3: intros; apply goodB_cons; [lia|assumption].
    - intros L s X _ [_ G]. apply goodB_cons; [lia|].
      destruct L; cbn in *; intuition lia.
    - cbn. lia. }
  rewrite E in H. exact H.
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
  pose proof (goodB_end W K Hs) as HK.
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
    destruct g as [|[|[|[|g]]]]; cbn [v2W] in Hv; inversion Hv; subst; (split; [|auto]);
      (refine (walk_good _ _ _ _ _ _ Hw); [goodtac | spotac | bodtac]).
Qed.
Definition mk1 (X : list rt) (g : nat) : option (list rt * tailT * nat) :=
  match g with O => roundT (X ++ [T0; T0]) t1 | _ => mcontact X t1 g end.
Definition dq1 (g : nat) : Z := match g with O => -3 | S O => 18 | 2%nat => -9 | _ => 12 end.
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
    { cbn [app]. cbv [roundT rest]. rewrite (sweepE_app W [3] _ _ Hs). cbn [sweepE endT Nat.leb Nat.eqb].
      rewrite lin3w_wipe.walk_fold by (repeat constructor; try lia; inversion HFs; auto).
      eexists. reflexivity. }
    destruct HR as [Y HR]. exists Y. split; [exact HR|]. split; [apply (t1_g0_round _ _ _ _ l0 n r HR)|].
    split; [apply (roundT_q _ _ _ _ _ HR)|].
    cbn [app] in HR. cbv [roundT rest] in HR. rewrite (sweepE_app W [3] _ _ Hs) in HR. cbn [sweepE endT Nat.leb Nat.eqb] in HR.
    destruct (walk (3 :: 2 :: s :: K) [T1]) as [Y'|] eqn:Hw; inversion HR; subst.
    refine (walk_good _ _ _ _ _ _ Hw); [| eexists; left; reflexivity | reflexivity].
    destruct K as [|u K]; cbn in HK |- *; [lia|]. destruct HK as [_ [? HK]]. repeat split; try lia. exact HK.
  - assert (HM : exists Y, mcontact (Tp :: T1 :: W) t1 (S g) = Some (Y, t1, 4)).
    { cbn [mcontact]. rewrite Hs. cbn [mend].
      destruct g as [|[|[|g]]]; [| | |lia]; cbn [mend].
      all: rewrite lin3w_wipe.walk_fold by (repeat constructor; try lia; inversion HFs; auto);
        eexists; reflexivity. }
    destruct HM as [Y HM]. exists Y. split; [destruct g; exact HM|].
    split; [apply (mcontact_sound _ _ _ _ _ _ l0 n r HM)|].
    split; [rewrite (mcontact_q_t1 _ _ _ _ _ HM); destruct g as [|[|[|g]]]; reflexivity|].
    apply (mcontact_lang _ _ _ _ _ _ HM).
Qed.
Lemma cfgR_is_cfgr_w l0 n X r : cfgR l0 n X r = lin3w_wipe.cfgr l0 n X r.
Proof. reflexivity. Qed.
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
Import lin3r_rules lin3r_round lin3w_cells lin3w_wipe.
Lemma zeros_snoc' m (x : side) : [0]^^m *> 0 >> x = 0 >> [0]^^m *> x.
Proof. apply zeros_snoc. Qed.
Lemma rs_rep_nil m r : rs (repeat Tp m) r = [0]^^m *> r.
Proof. rewrite <- (app_nil_r (repeat Tp m)), rs_repP. reflexivity. Qed.
Theorem ovf_pp_wipe l K n Y' r :
  cfgr (ls l K) n (Tp :: Tp :: T1 :: Y') r -[tm]->+ CHr l K (repeat Tp (S n)) ([1;1;1;1;1;1;1] *> rs Y' r).
Proof.
  unfold cfgr, CHr, base. cbn [ls rs rc].
  eapply progress_evstep_trans.
  - apply (c_ovf_pp ([1]^^n *> ls l K) ([1;1;1] *> rs Y' r)).
  - change ([1] *> [1]^^n *> ls l K) with (ls l K <* [1]^^(S n)).
    eapply evstep_trans.
    + apply (wipe_ev (S n) (ls l K) ([0;1;1;1;1] *> [1;1;1] *> rs Y' r)).
    + rewrite rs_rep_nil.
      replace ([1] *> [0]^^(S n) *> [0;1;1;1;1] *> [1;1;1] *> rs Y' r)
        with ([1;0] *> [0]^^(S n) *> [1;1;1;1;1;1;1] *> rs Y' r)
        by (change ([0;1;1;1;1] *> [1;1;1] *> rs Y' r) with (0 >> [1;1;1;1;1;1;1] *> rs Y' r);
            rewrite zeros_snoc'; reflexivity).
      apply evstep_refl.
Qed.
Lemma death_generic l K n IN D r :
  (forall l' r', l' <* <[1;1;0;0] {{C}}> IN *> r' -[tm]->+ l' {{C}}> ([1;0;0;0;0;0] ++ D) *> r') ->
  ls l K <* [1]^^(2 + n) <* [0;0] {{C}}> IN *> r -[tm]->+ CHr l K (repeat Tp (4 + n)) (D *> r).
Proof.
  intro Hc. eapply progress_evstep_trans.
  - apply (Hc ([1]^^n *> ls l K) r).
  - eapply evstep_trans.
    + apply (wipe_ev n (ls l K) ([0;0;0;0;0] *> D *> r)).
    + unfold CHr. rewrite rs_rep_nil.
      replace ([1] *> [0]^^n *> [0;0;0;0;0] *> D *> r) with ([1;0] *> [0]^^(4 + n) *> D *> r).
      * apply evstep_refl.
      * change ([0;0;0;0;0] *> D *> r) with (0 >> 0 >> 0 >> 0 >> 0 >> D *> r).
        rewrite !zeros_snoc'. reflexivity.
Qed.
Theorem death_100_e l K n r : cfgr (ls l K) (2 + n) [T1;T0;T0] ([0;0;0;0] *> r) -[tm]->+
  CHr l K (repeat Tp (4 + n)) ([1;1;1;1;1;1;0;1;1;1;1;1;1;1] *> r).
Proof. exact (death_generic l K n [1;0;0;1;1;1;1;1;1;1;1;1;0;0;0;0] [1;1;1;1;1;1;0;1;1;1;1;1;1;1] r (fun l' r' => c_death_100_e l' r')). Qed.
Theorem death_100_1 l K n r : cfgr (ls l K) (2 + n) [T1;T0;T0] ([1;0;0;0;0] *> r) -[tm]->+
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

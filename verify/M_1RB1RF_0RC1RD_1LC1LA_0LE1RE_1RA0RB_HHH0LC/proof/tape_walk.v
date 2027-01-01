(* Tape written as runs, the walk of the head back over the stack, and the contact with a marker. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith ZArith Lia.
From L3 Require digit_pass machine_rules register_round sweep_round sweep_tape.
Import ListNotations.
Import machine_rules sweep_tape sweep_round register_round digit_pass.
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
Lemma ls_append l (K1 K2 : list nat) : ls l (K1 ++ K2) = ls (ls l K2) K1.
Proof. induction K1 as [|t K1 IH]; [reflexivity|]. cbn [app ls]. rewrite IH. reflexivity. Qed.
Definition run := (Sym * N)%type.
Fixpoint den (LL : list run) (r : side) : side :=
  match LL with [] => r | (b, n) :: L' => [b]^^(N.to_nat n) *> den L' r end.
Definition rcfg := (Q * list run * Sym * list run)%type.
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
Lemma denote_rc0 : denoteAt rc0 0inf 0inf = c0.
Proof. reflexivity. Qed.
Lemma c_m1 : forall l r, l <* <[1;0] {{B}}> [1;0;1;1;1;1;1;1;0;0;0;0] *> r -[tm]->*
                         l {{C}}> [1;0;0;0;1;1;1;1;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Definition mk6 : list Sym := [1;1;1;1;1;1].
Lemma rs_dt d r : rs (register_round.dt d) r = [0]^^d *> [1;1;1] *> r.
Proof.
  destruct d as [|k]; [reflexivity|]. cbn [register_round.dt]. rewrite rs_repP. cbn [rs rc].
  change ([0;1;1;1] *> r) with (0 >> [1;1;1] *> r). rewrite zeros_snoc. reflexivity.
Qed.
Definition idw (T : tailT) (g : nat) : option (list rt * tailT) :=
  match T, g with
  | tE, _ => Some (register_round.dt g ++ [T0], tE)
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
(* THE CONTACT WITH THE MARKER behind g = 1 to 3 blanks. If the tail holds the last digits l <= 1 and 0, the stack stays, and l, the gap and the marker
   become the digits vdg, with the tail vT and vc blanks read. *)
Definition vdg (l g : nat) : list nat := match g with 1 => [l + 2] | 2 => [l + 5; 0] | _ => [l + 6; 0] end%nat.
Definition vT (g : nat) : tailT := match g with 1%nat => t1 | _ => tE end.
Definition vc (g : nat) : nat := match g with 1 => 0 | _ => 4 end%nat.
Lemma low_mark l g K a r : (l <= 1)%nat -> (1 <= g <= 3)%nat ->
  CBr a (sk K) [] (tc (tailOf l) *> [0]^^g *> mk6 *> [0]^^(vc g) *> r) -[tm]->* CHr a [] (enc (inc_head (rev K ++ vdg l g))) (tc (vT g) *> r).
Proof.
  intros Hl Hg. set (A := ls a (sk K)).
  assert (E : exists p D, vdg l g = p :: D /\ CBr a (sk K) [] (tc (tailOf l) *> [0]^^g *> mk6 *> [0]^^(vc g) *> r) -[tm]->* CHr a (sk K) (repeat Tp p ++ T1 :: enc D) (tc (vT g) *> r)).
  { destruct l as [|[|l]]; [| |lia]; destruct g as [|[|[|[|g]]]]; try lia; do 2 eexists; (split; [reflexivity|]); unfold CBr, CHr; fold A;
      cbv [vdg vT vc tailOf rs repeat app rc tc lpow mk6 Str_app enc dt Nat.add]; es' & A r. }
  destruct E as (p & D & -> & E). exact (evstep_trans _ _ _ _ E (walk_back K p D a _)).
Qed.
Definition at_mark (K : list nat) (T : tailT) (g : nat) : option (list nat * tailT * nat) :=
  let low l K := match g with 1%nat | 2%nat | 3%nat => Some (rev_append K (vdg l g), vT g, vc g) | _ => None end in
  match T with
  | t11 => low 0%nat K
  | t011 => low 1%nat K
  | t0011 => match K with 0%nat :: b :: K1 => low 0%nat (1%nat :: S b :: K1) | _ => None end
  | t1 => match g, K with
    | 1, k :: K1 => Some (rev_append K1 [2 + k; 0; 0], t1, 4)
    | 2, 0 :: b :: K1 => Some (rev_append K1 [S b; 1; 1; 0], t1, 4)
    | 2, S m :: K1 => Some (rev_append K1 [m; 0; 0], t1, 0)
    | 3, 0 :: b :: K1 => Some (rev_append K1 [S b; 3; 0; 0], t1, 4)
    | _, _ => None end%nat
  | tE => None end.
Lemma at_mark_sound K T g D T' c l r : at_mark K T g = Some (D, T', c) ->
  CBr l (sk K) [] (tc T *> [0]^^g *> mk6 *> [0]^^c *> r) -[tm]->* CHr l [] (enc (inc_head D)) (tc T' *> r).
Proof.
  intro H. assert (Low : forall a K, (a <= 1)%nat -> match g with 1%nat | 2%nat | 3%nat => Some (rev_append K (vdg a g), vT g, vc g) | _ => None end = Some (D, T', c) ->
    CBr l (sk K) [] (tc (tailOf a) *> [0]^^g *> mk6 *> [0]^^c *> r) -[tm]->* CHr l [] (enc (inc_head D)) (tc T' *> r)).
  { clear. intros a K Ha H. assert (G : (1 <= g <= 3)%nat) by (destruct g as [|[|[|[|g]]]]; [discriminate|lia..|discriminate]).
    replace (match g with 1%nat | 2%nat | 3%nat => Some (rev_append K (vdg a g), vT g, vc g) | _ => None end) with (Some (rev_append K (vdg a g), vT g, vc g)) in H by (destruct g as [|[|[|[|g]]]]; [lia|reflexivity..|lia]).
    injection H as <- <- <-. rewrite rev_append_rev. exact (low_mark a g K l r Ha G). }
  destruct T; cbn [at_mark] in H; [discriminate| |exact (Low 0%nat K ltac:(lia) H)|exact (Low 1%nat K ltac:(lia) H)|].
  - destruct g as [|[|[|[|g]]]]; try discriminate; destruct K as [|k K]; try discriminate; [|destruct k as [|m]; [destruct K as [|b K]; [discriminate|]|]|destruct k; [destruct K as [|b K]; [discriminate|]|discriminate]];
      injection H as <- <- <-; rewrite ?rev_append_rev.
    + exact (evstep_trans _ _ _ _ (ep_t1_g1 l (S k) (sk K) r) (walk_back K (2 + k) [0; 0]%nat l _)).
    + change (tc t1 *> [0]^^2 *> mk6 *> [0]^^4 *> r) with ([1;0;0] *> mk6 *> [0;0;0;0] *> r). eapply evstep_trans; [apply (st_merge1 l (sk K) (2 + b))|].
      change (CBr l (3 :: S (2 + b) :: sk K)%nat [] ([1] *> mk6 *> [0;0;0;0] *> r)) with (CBr l (3 :: S (2 + b) :: sk K)%nat [T0; T0] ([1] *> [0;0;0;0] *> r)).
      eapply evstep_trans; [apply st_T0r|]. eapply evstep_trans; [apply st_T0r|]. eapply evstep_trans; [apply st_merge1|].
      eapply evstep_trans; [apply (st_turn1 l (sk (1 :: 1 :: S b :: K)%nat) 0 r)|]. pose proof (walk_back (1 :: 1 :: S b :: K)%nat 0 [] l (tc t1 *> r)) as Q. cbn [rev] in Q. rewrite <- !app_assoc in Q. exact Q.
    + eapply evstep_trans; [apply (st_turn1 l (sk K) m (mk6 *> r))|]. pose proof (walk_back K m [0; 0]%nat l (tc t1 *> r)) as Q. unfold CHr in Q at 1. rewrite rs_repP in Q. unfold CHr at 1. rewrite rs_repP. exact Q.
    + eapply evstep_trans; [apply (st_merge1 l (sk K) (2 + b))|]. eapply evstep_trans; [apply (ep_t1_g1 l 2 (sk (S b :: K)%nat) r)|].
      pose proof (walk_back (S b :: K)%nat 3 [0; 0]%nat l (tc t1 *> r)) as Q. cbn [rev] in Q. rewrite <- app_assoc in Q. exact Q.
  - destruct K as [|[|k] [|b K]]; try discriminate. exact (evstep_trans _ _ _ _ (st_merge_end l (sk K) (2 + b) _) (Low 0%nat (1 :: S b :: K)%nat ltac:(lia) H)).
Qed.
Definition mcontact (D : list nat) (T : tailT) (g : nat) : option (list nat * tailT * nat) :=
  match D with 2%nat :: D1 => match dsc [1%nat] D1 with DEnd K => match at_mark K T g with Some (D', T', c) => Some (inc_head D', T', c) | None => None end | _ => None end | _ => None end.
Theorem mcontact_sound D T g D' T' c l n r : mcontact D T g = Some (D', T', c) ->
  cfgR l n (enc D) (tc T *> [0]^^g *> mk6 *> [0]^^c *> r) -[tm]->+ cfgR l (3 + n) (enc D') (tc T' *> r).
Proof.
  destruct D as [|[|[|[|d]]] D]; try discriminate. cbn [mcontact]. pose proof (pass_run D [1%nat] (base l (3 + n)) (tc T *> [0]^^g *> mk6 *> [0]^^c *> r)) as P.
  destruct (dsc [1%nat] D) as [|K|]; try discriminate. destruct (at_mark K T g) as [[[D1 T1] c1]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <-.
  exact (progress_evstep_trans _ _ _ _ (st_gadgetr l n (enc D) _) (evstep_trans _ _ _ _ P (at_mark_sound _ _ _ _ _ _ _ _ E))).
Qed.
Lemma c_ovf_pp : forall l r, l <* <[0;0] {{C}}> [1;0;0;0;0] *> r -[tm]->+ l <* <[1] {{C}}> [1;0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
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
            rewrite sweep_tape.zeros_snoc; reflexivity).
      apply evstep_refl.
Qed.
Definition XP : list rt := [Tp;T1;T0;T1;T0;T1;T1;T1;T0;T0;T1;T0;T0;T0;T1;T0;T1;T1;T1;T1;T0;Tp;T1;T1;T0;T1;Tp;T1;T1;Tp;T1;T0;T0].
Lemma leftend_plain r :
  (C, (0inf, S1, [S0]^^220 *> r)) -[tm]->+
  sweep_round.cfgR 0inf 156 XP ([S1] *> r).
Proof.
  unfold sweep_round.cfgR, sweep_round.CHr, base, XP.
  cbn [ls rs rc lpow Str_app app]. es' & r.
Qed.

From L3 Require Import c0_to_c0_closure.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Definition wcfg := (Q * list Sym * Sym * list Sym)%type.
Definition wden (l r : side) (c : wcfg) : Q * tape :=
  let '(q, lw, h, rw) := c in (q, (lw *> l, h, rw *> r)).
Definition wstep (c : wcfg) : option wcfg :=
  let '(q, lw, h, rw) := c in
  match tm (q, h) with
  | None => None
  | Some (s', L, q') => match lw with a :: lw' => Some (q', lw', a, s' :: rw) | [] => None end
  | Some (s', R, q') => match rw with a :: rw' => Some (q', s' :: lw, a, rw') | [] => None end
  end.
Lemma wstep_sound l r c c' : wstep c = Some c' -> wden l r c -[tm]-> wden l r c'.
Proof.
  destruct c as [[[q lw] h] rw]. unfold wstep.
  destruct (tm (q, h)) as [[[s' []] q']|] eqn:Ht; intro H; try discriminate.
  - destruct lw as [|a lw']; [discriminate|]. injection H as <-. cbn [wden].
    exact (step_left (l := a >> lw' *> l) (r := rw *> r) Ht).
  - destruct rw as [|a rw']; [discriminate|]. injection H as <-. cbn [wden].
    exact (step_right (l := lw *> l) (r := a >> rw' *> r) Ht).
Qed.
Definition wstop (c : wcfg) : bool :=
  match c with (C, [], _, _) => true | _ => false end.
Fixpoint wrun (fuel : nat) (c : wcfg) (k : N) : option (wcfg * N) :=
  if wstop c then Some (c, k) else
  match fuel with
  | O => None
  | S f => match wstep c with Some c' => wrun f c' (N.succ k) | None => None end
  end.
Lemma wrun_sound l r fuel : forall c k c' k', wrun fuel c k = Some (c', k') ->
  exists t, N.to_nat k' = N.to_nat k + t /\ wden l r c -[tm]->> t / wden l r c'.
Proof.
  induction fuel as [|f IH]; intros c k c' k' H; cbn [wrun] in H.
  - destruct (wstop c); [|discriminate]. injection H as <- <-. exists 0. split; [lia|]. apply multistep_0.
  - destruct (wstop c).
    + injection H as <- <-. exists 0. split; [lia|]. apply multistep_0.
    + destruct (wstep c) as [c1|] eqn:Hs; [|discriminate].
      destruct (IH _ _ _ _ H) as [t [Ht Hr]]. exists (S t). split; [lia|].
      eapply multistep_S; [apply (wstep_sound l r _ _ Hs)|exact Hr].
Qed.
Definition WFUEL : nat := 200000.
Definition lwin (Lc : list Sym) (z : nat) : option (list Sym * N) :=
  match Lc ++ repeat S0 z with
  | h :: rw =>
    match wrun WFUEL (B, [], h, rw) 0%N with
    | Some ((C, [], S1, S0 :: S0 :: rest), k) => Some (rest, k)
    | _ => None
    end
  | [] => None
  end.
Lemma sweep01 U : forall D l r, D <> [] -> Forall (fun x => x <= 1) U ->
  CBr l (stk D) (enc U) r -[tm]->* CBr l (stk (D ++ U)) [] r.
Proof.
  induction U as [|u U IH]; intros D l r HD HU.
  - rewrite app_nil_r. apply evstep_refl.
  - inversion HU as [|? ? Hu HU']; subst.
    replace (D ++ u :: U) with ((D ++ [u]) ++ U) by (rewrite <- app_assoc; reflexivity).
    destruct u as [|[|u]]; [| |lia]; cbn [enc dt repeat app].
    + eapply evstep_trans; [apply st_T0r|].
      replace (2 :: stk D) with (stk (D ++ [0])) by (rewrite stk_snoc; reflexivity).
      apply IH; [intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate | exact HU'].
    + eapply evstep_trans; [apply st_T1r|].
      replace (3 :: stk D) with (stk (D ++ [1])) by (rewrite stk_snoc; reflexivity).
      apply IH; [intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate | exact HU'].
Qed.
Definition LBw (c c' : Q * tape) (k : N) : Prop := exists t, N.to_nat k <= t /\ c -[tm]->> t / c'.
Lemma LBw_trans c1 c2 c3 a b : LBw c1 c2 a -> LBw c2 c3 b -> LBw c1 c3 (a + b).
Proof.
  intros [t1 [H1 R1]] [t2 [H2 R2]]. exists (t1 + t2). split; [lia|]. eapply multistep_trans; eassumption.
Qed.
Lemma LBw_ev c1 c2 : c1 -[tm]->* c2 -> LBw c1 c2 0.
Proof. intro H. destruct (evstep_multistep _ _ _ H) as [t Ht]. exists t. split; [lia|exact Ht]. Qed.
Lemma LBw_eq c1 c2 : c1 = c2 -> LBw c1 c2 0.
Proof. intros ->. exists 0. split; [lia|apply multistep_0]. Qed.
Theorem win_round U Lc z Lc' k l0 n r : Forall (fun x => x <= 1) U -> lwin Lc z = Some (Lc', k) ->
  LBw (cfgR l0 n (enc (2 :: U)) ((Lc ++ repeat S0 z) *> r)) (cfgR l0 (3 + n) (enc (2 :: U)) (Lc' *> r)) k.
Proof.
  intros HU H. unfold lwin in H.
  destruct (Lc ++ repeat S0 z) as [|h rw] eqn:HW; [discriminate|].
  destruct (wrun WFUEL (B, [], h, rw) 0%N) as [[[[[q lw] h'] rw'] k']|] eqn:Hr; [|discriminate].
  destruct q; try discriminate H. destruct lw; try discriminate H. destruct h'; try discriminate H.
  destruct rw' as [|[] [|[] rest]]; try discriminate H. injection H as <- <-.
  set (l := base l0 (3 + n)).
  replace k' with (0 + (k' + 0))%N by lia.
  apply LBw_trans with (c2 := CBr l (stk (1 :: U)) [] ((h :: rw) *> r)).
  { apply LBw_ev. change (enc (2 :: U)) with (Tp :: T1 :: enc U).
    apply evstep_trans with (c' := CBr l [3] (enc U) ((h :: rw) *> r)).
    - apply progress_evstep. apply st_gadgetr.
    - change [3] with (stk [1]). apply (sweep01 U [1] l _ ltac:(discriminate) HU). }
  apply LBw_trans with (c2 := CHr l (stk (1 :: U)) [Tp] (rest *> r)).
  { destruct (wrun_sound (ls l (stk (1 :: U))) r _ _ _ _ _ Hr) as [t [Ht Hm]].
    exists t. split; [lia|]. cbn [wden Str_app] in Hm. unfold CBr, CHr. cbn [rs rc Str_app].
    exact Hm. }
  apply LBw_ev.
  assert (Hw : walk (stk (1 :: U)) [Tp] = Some (enc (2 :: U) ++ [])).
  { rewrite walk_stk by (clear; try discriminate; reflexivity). reflexivity. }
  rewrite app_nil_r in Hw.
  apply (walk_soundr _ _ _ l (rest *> r) Hw). exists (@nil rt). right. reflexivity.
Qed.
Fixpoint lwinK (K : nat) (z : nat) (Lc : list Sym) : option (list Sym * N) :=
  match K with
  | O => Some (Lc, 0%N)
  | S K' => match lwin Lc z with
            | Some (Lc1, k1) => match lwinK K' z Lc1 with Some (Lc2, k2) => Some (Lc2, (k1 + k2)%N) | None => None end
            | None => None
            end
  end.
Lemma app_assoc_str (A B : list Sym) (r : side) : (A ++ B) *> r = A *> B *> r.
Proof. apply Str_app_assoc. Qed.
Lemma repeat_add_S0 a b : repeat S0 (a + b) = repeat S0 a ++ repeat S0 b.
Proof. apply repeat_app. Qed.
Theorem win_rounds U K z : forall Lc Lc' k l0 n r, Forall (fun x => x <= 1) U -> lwinK K z Lc = Some (Lc', k) ->
  LBw (cfgR l0 n (enc (2 :: U)) ((Lc ++ repeat S0 (K * z)) *> r)) (cfgR l0 (3 * K + n) (enc (2 :: U)) (Lc' *> r)) k.
Proof.
  induction K as [|K IH]; intros Lc Lc' k l0 n r HU H; cbn [lwinK] in H.
  - injection H as <- <-. rewrite app_nil_r. apply LBw_eq. reflexivity.
  - destruct (lwin Lc z) as [[Lc1 k1]|] eqn:H1; [|discriminate].
    destruct (lwinK K z Lc1) as [[Lc2 k2]|] eqn:H2; [|discriminate]. injection H as <- <-.
    replace (S K * z) with (z + K * z) by lia. rewrite repeat_add_S0, app_assoc, app_assoc_str.
    eapply LBw_trans.
    + apply (win_round U Lc z Lc1 k1 l0 n _ HU H1).
    + rewrite <- app_assoc_str. replace (3 * S K + n) with (3 * K + (3 + n)) by lia. apply IH; assumption.
Qed.
Lemma cfgR_cells l0 n X Y (w : list Sym) r : cfgR l0 n X ((flat Y ++ w) *> r) = cfgR l0 n (X ++ Y) (w *> r).
Proof.
  unfold cfgR, CHr. rewrite rs_app, (rs_flat Y), Str_app_assoc. reflexivity.
Qed.
Lemma cfgR_cells_l l0 n X Y (w : list Sym) r : cfgR l0 n (X ++ Y) (w *> r) = cfgR l0 n X ((flat Y ++ w) *> r).
Proof. symmetry. apply cfgR_cells. Qed.

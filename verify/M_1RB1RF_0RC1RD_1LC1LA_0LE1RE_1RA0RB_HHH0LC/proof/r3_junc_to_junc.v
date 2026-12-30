(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk r_to_t_count.
From L3 Require lin3b2_sim.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3r3_win.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_sim.
(* The first cell of rw is under the head. On reaching the right cut
   we can stop, but cannot take another step without reading the tail. *)
Definition wcfg := (Q * list Sym * list Sym)%type.
Definition wden (l r : side) (c : wcfg) : Q * tape := let '(q, lw, rw) := c in lw *> l {{q}}> rw *> r.
Definition wstep (c : wcfg) : option wcfg :=
  let '(q, lw, rw) := c in
  match rw with
  | [] => None
  | h :: rw' =>
    match tm (q, h) with
    | None => None
    | Some (s', L, q') => match lw with a :: lw' => Some (q', lw', a :: s' :: rw') | [] => None end
    | Some (s', R, q') => Some (q', s' :: lw, rw')
    end
  end.
Lemma wstep_sound l r c c' : wstep c = Some c' -> wden l r c -[tm]-> wden l r c'.
Proof.
  destruct c as [[q lw] rw]. unfold wstep.
  destruct rw as [|h rw']; [discriminate|].
  destruct (tm (q, h)) as [[[s' []] q']|] eqn:Ht; intro H; try discriminate.
  - destruct lw as [|a lw']; [discriminate|]. injection H as <-. cbn [wden].
    exact (step_left (l := a >> lw' *> l) (r := rw' *> r) Ht).
  - injection H as <-. cbn [wden].
    exact (step_right (l := lw *> l) (r := rw' *> r) Ht).
Qed.
(* Remember the configuration as well as the time of the latest
   candidate. A failed search can then return it without replaying. *)
Fixpoint search (stop keep : wcfg -> bool) (fuel : nat) (c : wcfg) (i : nat) (best : option (wcfg * nat)) :=
  match fuel with
  | O => best
  | S f =>
    match wstep c with
    | None => best
    | Some d => if stop d then Some (d, S i)
                else search stop keep f d (S i) (if keep d then Some (d, S i) else best)
    end
  end.
Lemma search_sound stop keep l r start fuel :
  let reached := fun d n => wden l r start -[tm]->> n / wden l r d in
  let valid := fun best => match best with Some (d,n) => reached d n | None => True end in
  forall c i best, reached c i -> valid best -> valid (search stop keep fuel c i best).
Proof.
  intros reached valid. induction fuel as [|f IH]; intros c i best R B; cbn [search]; [exact B|].
  destruct (wstep c) as [d|] eqn:E; [|exact B].
  assert (D:reached d (S i)).
  { unfold reached. rewrite <- Nat.add_1_r. eapply multistep_trans; [exact R|].
    eapply multistep_S; [exact (wstep_sound l r c d E)|apply multistep_0]. }
  destruct (stop d); [exact D|]. apply IH; [exact D|].
  destruct (keep d); [exact D|exact B].
Qed.

Definition returnC (c : wcfg) : bool :=
  match c with (C, [], _) => true | _ => false end.
Definition WFUEL : nat := 200000.
Definition localReturn (fuel : nat) (Lc : list Sym) : option (list Sym * N) :=
  match search returnC (fun _ => false) fuel (B, [], Lc) 0 None with
  | Some ((C, [], S1 :: S0 :: S0 :: rest), n) => Some (rest, N.of_nat n)
  | _ => None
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
Lemma LBw_trans c1 c2 c3 a b : LB c1 c2 a -> LB c2 c3 b -> LB c1 c3 (a + b).
Proof.
  intros [t1 [H1 R1]] [t2 [H2 R2]]. exists (t1 + t2). split; [lia|]. eapply multistep_trans; eassumption.
Qed.
Lemma LBw_ev c1 c2 : c1 -[tm]->* c2 -> LB c1 c2 0.
Proof. intro H. destruct (evstep_multistep _ _ _ H) as [t Ht]. exists t. split; [lia|exact Ht]. Qed.
Theorem one_return fuel U Lc Lc' k l0 n r : Forall (fun x => x <= 1) U -> localReturn fuel Lc = Some (Lc', k) ->
  LB (cfgR l0 n (enc (2 :: U)) (Lc *> r)) (cfgR l0 (3 + n) (enc (2 :: U)) (Lc' *> r)) k.
Proof.
  intros HU H. unfold localReturn in H.
  destruct (search returnC (fun _ => false) fuel (B, [], Lc) 0 None)
    as [[[[q lw] rw'] k']|] eqn:Hr; [|discriminate].
  destruct q; try discriminate H. destruct lw; try discriminate H.
  destruct rw' as [|[] [|[] [|[] rest]]]; try discriminate H. injection H as <- <-.
  set (l := base l0 (3 + n)).
  replace (N.of_nat k') with (0 + (N.of_nat k' + 0))%N by lia.
  apply LBw_trans with (c2 := CBr l (stk (1 :: U)) [] (Lc *> r)).
  { apply LBw_ev. change (enc (2 :: U)) with (Tp :: T1 :: enc U).
    apply evstep_trans with (c' := CBr l [3] (enc U) (Lc *> r)).
    - apply progress_evstep. apply st_gadgetr.
    - change [3] with (stk [1]). apply (sweep01 U [1] l _ ltac:(discriminate) HU). }
  apply LBw_trans with (c2 := CHr l (stk (1 :: U)) [Tp] (rest *> r)).
  { set (start := (B, [], Lc) : wcfg).
    pose proof (search_sound returnC (fun _ => false) (ls l (stk (1 :: U))) r start fuel
                  start 0 None (multistep_0 _ _) I) as Run.
    unfold start in Run. rewrite Hr in Run. exists k'. split; [lia|exact Run]. }
  apply LBw_ev.
  assert (Hw : walk (stk (1 :: U)) [Tp] = Some (enc (2 :: U) ++ [])).
  { rewrite walk_stk by (clear; try discriminate; reflexivity). reflexivity. }
  rewrite app_nil_r in Hw.
  apply (walk_soundr _ _ _ l (rest *> r) Hw). exists (@nil rt). right. reflexivity.
Qed.
(* One return with a given number of extra blank cells. *)
Definition lwin Lc z := localReturn WFUEL (Lc ++ repeat S0 z).
Definition win_round U Lc z := one_return WFUEL U (Lc ++ repeat S0 z).
End lin3r3_win.

Module lin3r3_junc.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_sim lin3r3_win.
(* Keep a fixed right cut during successive returns. All the blank
   cells needed by the returns enter the local window at the start. *)
Fixpoint lwinK (fuel : nat) (K : nat) (Lc : list Sym) : option (list Sym * N) :=
  match K with
  | O => Some (Lc, 0%N)
  | S K' => match localReturn fuel Lc with
            | Some (Lc1, k1) => match lwinK fuel K' Lc1 with Some (Lc2, k2) => Some (Lc2, (k1 + k2)%N) | None => None end
            | None => None
            end
  end.
Theorem win_rounds fuel U K : forall Lc Lc' k l0 n r, Forall (fun x => x <= 1) U -> lwinK fuel K Lc = Some (Lc', k) ->
  LB (cfgR l0 n (enc (2 :: U)) (Lc *> r)) (cfgR l0 (3 * K + n) (enc (2 :: U)) (Lc' *> r)) k.
Proof.
  induction K as [|K IH]; intros Lc Lc' k l0 n r HU H; cbn [lwinK] in H.
  - injection H as <- <-. apply LBw_ev, evstep_refl.
  - destruct (localReturn fuel Lc) as [[Lc1 k1]|] eqn:H1; [|discriminate].
    destruct (lwinK fuel K Lc1) as [[Lc2 k2]|] eqn:H2; [|discriminate]. injection H as <- <-.
    eapply LBw_trans; [exact (one_return fuel U Lc Lc1 k1 l0 n r HU H1)|].
    replace (3 * S K + n) with (3 * K + (3 + n)) by lia. apply IH; assumption.
Qed.
End lin3r3_junc.

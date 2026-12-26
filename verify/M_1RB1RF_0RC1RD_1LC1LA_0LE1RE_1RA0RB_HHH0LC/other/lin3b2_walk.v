From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3b2_sim.
From Coq Require Import List Arith Lia NArith PArith Bool.
Import ListNotations.
Fixpoint stack_runs (K : list nat) : list run :=
  match K with [] => [] | t :: K' => (S0, 1%N) :: (S1, N.of_nat t) :: stack_runs K' end.
Lemma stack_runs_den K L : den (stack_runs K ++ L) 0inf = ls (den L 0inf) K.
Proof.
  induction K as [|t K IH]; [reflexivity|]. cbn [stack_runs app den ls].
  rewrite IH, Nat2N.id. reflexivity.
Qed.
Definition normpush (x : run) (L : list run) : list run :=
  let '(b, n) := x in
  if (n =? 0)%N then L else
  match L with
  | (b', m) :: L' => if sym_eqb b b' then (b, (n + m)%N) :: L' else (b, n) :: L
  | [] => [(b, n)]
  end.
Lemma normpush_den x L r : den (normpush x L) r = den (x :: L) r.
Proof.
  destruct x as [b n]. unfold normpush. destruct (N.eqb_spec n 0) as [->|Hn]; [reflexivity|].
  destruct L as [|[b' m] L']; [reflexivity|].
  destruct (sym_eqb b b') eqn:E; [|reflexivity]. apply sym_eqb_true in E. subst b'.
  cbn [den]. rewrite N2Nat.inj_add, app_lpow_add. reflexivity.
Qed.
Definition napp (A L : list run) : list run := fold_right normpush L A.
Lemma napp_den A L r : den (napp A L) r = den (A ++ L) r.
Proof.
  induction A as [|x A IH]; [reflexivity|]. cbn [napp fold_right app] in *. unfold napp in IH.
  rewrite normpush_den. cbn [den]. destruct x. cbn [den]. rewrite IH. reflexivity.
Qed.
Fixpoint parse_stack (LL : list run) : list nat :=
  match LL with
  | (S0, n0) :: (S1, t) :: L' =>
      if (n0 =? 1)%N then if (2 <=? t)%N then if (t <=? 64)%N then N.to_nat t :: parse_stack L' else [] else []
      else []
  | _ => []
  end.
Definition walk_move (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, (S0, a) :: Rr) =>
    if (2 <=? a)%N then
      let K := parse_stack LL in
      match K with
      | [] => None
      | _ :: _ =>
        match strip (stack_runs K) LL with
        | Some Lrest =>
          let '(K', W') := lin3w_wipe.walk2 K [Tp] in
          Some ((C, napp (stack_runs K') Lrest, S1, napp (rle_cells (S0 :: flat W')) (pushn S0 (a - 2) Rr)), 0%N)
        | None => None
        end
      end
    else None
  | _ => None
  end.
Lemma walk_move_sound c c' k : walk_move c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] s] RR].
  destruct q; try discriminate. destruct s; try discriminate.
  destruct RR as [|[[] a] Rr]; cbn [walk_move]; try discriminate.
  destruct (2 <=? a)%N eqn:Ea; [|discriminate]. apply N.leb_le in Ea.
  destruct (parse_stack LL) as [|t0 K0] eqn:EK; [discriminate|].
  destruct (strip (stack_runs (t0 :: K0)) LL) as [Lrest|] eqn:ES; [|discriminate].
  set (W := [Tp]).
  destruct (lin3w_wipe.walk2 (t0 :: K0) W) as [K' W'] eqn:EW.
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  apply strip_spec in ES.
  assert (HW : lin3w_wipe.startsPO' W = true) by reflexivity.
  set (Rr' := pushn S0 (a - 2) Rr).
  pose proof (lin3w_wipe.walk2_sound (t0 :: K0) W (den Lrest 0inf) (den Rr' 0inf) HW) as H1.
  rewrite EW in H1. cbn [fst snd] in H1.
  apply multistep_evstep_iff in H1. destruct H1 as [n H1].
  exists n. split; [cbn; lia|].
  unfold lin3w_wipe.CHr in H1.
  rewrite !denote_eq, !napp_den, ES, !stack_runs_den, den_app, rle_cells_den.
  match goal with |- context [den (?h :: Rr) ?z] =>
    assert (E : den (h :: Rr) z = S0 >> flat W *> den Rr' z) end.
  { unfold Rr'. rewrite pushn_den. cbn [den flat flat_map rc app Str_app].
    replace (N.to_nat a) with (S (S (N.to_nat (a - 2)))) by lia. reflexivity. }
  rewrite !rs_flat in H1.
  assert (H1' : (C, (ls (den Lrest 0inf) (t0 :: K0), S1, S0 >> flat W *> den Rr' 0inf)) -[tm]->> n /
                (C, (ls (den Lrest 0inf) K', S1, (S0 :: flat W') *> den Rr' 0inf))) by exact H1.
  rewrite <- E in H1'. exact H1'.
Qed.

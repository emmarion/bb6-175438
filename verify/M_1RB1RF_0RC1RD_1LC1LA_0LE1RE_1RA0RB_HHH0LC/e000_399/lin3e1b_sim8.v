From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_walk lin3b2_fast lin3e1b_fastphi2.
From Coq Require Import List Arith Lia NArith PArith Bool.
Import ListNotations.
Fixpoint refine8 (fuel : nat) (Fm : fam) (s g k : N) (cs : nat) : option (N * (list nat * tailT) * N) :=
  match fuel with
  | O => None
  | S f => if (k =? 0)%N then None else
           let PS := phiFNW2 Fm (s - k) in
           let u := (3 * k + N.of_nat (cellsP PS) - N.of_nat cs)%N in
           if (u <=? g)%N then Some (k, PS, u) else refine8 f Fm s g (k - ((u - g) / 3 + 1)) cs
  end.
Definition choose8 (Fm : fam) (s : N) (cs : nat) (R' : list run) : option (N * (list nat * tailT) * N) :=
  match avail R' with
  | None => let PS := phiFNW2 Fm 0 in Some (s, PS, (3 * s + N.of_nat (cellsP PS) - N.of_nat cs)%N)
  | Some g => refine8 6 Fm s g (N.min s (g / 3)) cs
  end.
Lemma refine8_spec fuel : forall Fm s g k cs k' PS u, refine8 fuel Fm s g k cs = Some (k', PS, u) ->
  PS = phiFN Fm (s - k') /\ u = (3 * k' + N.of_nat (cellsP PS) - N.of_nat cs)%N.
Proof.
  induction fuel as [|f IH]; intros Fm s g k cs k' PS u H; cbn [refine8] in H; [discriminate|].
  destruct (k =? 0)%N; [discriminate|].
  destruct (_ <=? g)%N; [|eapply IH; exact H].
  injection H as <- <- <-. rewrite phiFNW2_eq. split; reflexivity.
Qed.
Lemma choose8_spec Fm s cs R' k PS u : choose8 Fm s cs R' = Some (k, PS, u) ->
  PS = phiFN Fm (s - k) /\ u = (3 * k + N.of_nat (cellsP PS) - N.of_nat cs)%N.
Proof.
  unfold choose8. destruct (avail R').
  - apply refine8_spec.
  - intro H. injection H as <- <- <-. rewrite N.sub_diag, phiFNW2_eq. split; reflexivity.
Qed.
Definition sweep_out (n : N) (L0 : list run) (K : list nat) (T : tailT) (R' : list run) : rcfg :=
  let RR := napp (rle_cells (tc T)) R' in
  (B, stack_runs K ++ (S0, 2%N) :: (S1, (n + 3)%N) :: L0, fst (pop RR), snd (pop RR)).
Definition try_sweep (n : N) (L0 : list run) (X : list rt) (T : tailT) (R' : list run) : option (rcfg * N) :=
  match X with
  | Tp :: T1 :: W => match sweepE [3] W with End K => Some (sweep_out n L0 K T R', 0%N) | _ => None end
  | _ => None
  end.
Lemma sweep_out_den n L0 K T R' :
  denote (sweep_out n L0 K T R') = CBr (base (den L0 0inf) (3 + N.to_nat n)) K [] (tc T *> den R' 0inf).
Proof.
  unfold sweep_out, CBr. cbn [rs].
  rewrite denote_eq, stack_runs_den.
  assert (HL : den ((S0, 2%N) :: (S1, (n + 3)%N) :: L0) 0inf = base (den L0 0inf) (3 + N.to_nat n)).
  { replace (3 + N.to_nat n) with (N.to_nat (n + 3)) by lia. apply left_split_spec. reflexivity. }
  rewrite HL.
  assert (HR : tc T *> den R' 0inf = fst (pop (napp (rle_cells (tc T)) R')) >> den (snd (pop (napp (rle_cells (tc T)) R'))) 0inf).
  { rewrite <- pop_den, napp_den, den_app, rle_cells_den. reflexivity. }
  rewrite HR. reflexivity.
Qed.
Lemma try_sweep_sound n L0 X T R' c' k : try_sweep n L0 X T R' = Some (c', k) ->
  LB (cfgR (den L0 0inf) (N.to_nat n) X (tc T *> den R' 0inf)) (denote c') k.
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [try_sweep] in H; try discriminate.
  destruct (sweepE [3] W) as [K0 W0|K|] eqn:Hs; try discriminate.
  apply Some_pair_inj in H. destruct H as [<- <-].
  rewrite sweep_out_den.
  set (r := tc T *> den R' 0inf).
  assert (H1 : cfgR (den L0 0inf) (N.to_nat n) (Tp :: T1 :: W) r -[tm]->* CBr (base (den L0 0inf) (3 + N.to_nat n)) K [] r).
  { apply progress_evstep. eapply progress_evstep_trans; [apply st_gadgetr|]. apply sweepE_end. exact Hs. }
  apply multistep_evstep_iff in H1. destruct H1 as [t H1].
  exists t. split; [cbn; lia|exact H1].
Qed.

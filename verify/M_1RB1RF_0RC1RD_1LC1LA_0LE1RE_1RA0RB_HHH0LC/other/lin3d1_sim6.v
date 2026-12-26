From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_dec lin3b2_sim lin3b2_walk lin3b2_fast.
From Coq Require Import List Arith Lia NArith PArith Bool.
Import ListNotations.
Definition denoteF (c : rcfg) (r : side) : Q * tape :=
  let '(q, LL, s, RR) := c in (q, (den LL 0inf, s, den RR r)).
Lemma denoteF_eq q LL s RR r : denoteF (q, LL, s, RR) r = (q, (den LL 0inf, s, den RR r)).
Proof. reflexivity. Qed.
Fixpoint popR (RR : list run) : option (Sym * list run) :=
  match RR with
  | [] => None
  | (b, N0) :: R' => popR R'
  | (b, Npos xH) :: R' => Some (b, R')
  | (b, Npos p) :: R' => Some (b, (b, Npos (Pos.pred p)) :: R')
  end.
Lemma popR_den RR b R' r : popR RR = Some (b, R') -> den RR r = b >> den R' r.
Proof.
  revert b R'. induction RR as [|[b0 [|p]] RR IH]; intros b R' H; cbn [popR] in H; [discriminate| |].
  - cbn [den N.to_nat lpow Str_app]. apply IH. exact H.
  - destruct p as [p|p|]; injection H as <- <-; cbn [den].
    + rewrite <- lpow_S_cons. rewrite (to_nat_pred p~1) by discriminate. reflexivity.
    + rewrite <- lpow_S_cons. rewrite (to_nat_pred p~0) by discriminate. reflexivity.
    + reflexivity.
Qed.
Definition pushR (b : Sym) (n : N) (RR : list run) : list run :=
  if (n =? 0)%N then RR else
  match RR with
  | (b', k) :: R' => if sym_eqb b b' then (b', (n + k)%N) :: R' else (b, n) :: RR
  | [] => [(b, n)]
  end.
Lemma pushR_den b n RR r : den (pushR b n RR) r = [b]^^(N.to_nat n) *> den RR r.
Proof.
  unfold pushR. destruct (N.eqb_spec n 0) as [->|Hn]; [reflexivity|].
  destruct RR as [|[b' k] R']; [reflexivity|].
  destruct (sym_eqb b b') eqn:E; [|reflexivity]. apply sym_eqb_true in E. subst b'.
  cbn [den]. rewrite N2Nat.inj_add, app_lpow_add. reflexivity.
Qed.
Definition restR (R' : list run) (u : N) : option (list run) :=
  if (u =? 0)%N then Some R' else
  match R' with
  | (S0, g) :: R'' => if (u <=? g)%N then Some (pushR S0 (g - u) R'') else None
  | _ => None
  end.
Lemma restR_spec R' u R2 r : restR R' u = Some R2 -> den R' r = [S0]^^(N.to_nat u) *> den R2 r.
Proof.
  unfold restR. destruct (N.eqb_spec u 0) as [->|Hu].
  - intro H. injection H as <-. reflexivity.
  - destruct R' as [|[[] g] R'']; try discriminate.
    destruct (N.leb_spec u g) as [Hle|Hle]; [|discriminate]. intro Hr. injection Hr as <-.
    rewrite pushR_den. cbn [den]. rewrite app_lpow_add. f_equal. f_equal. lia.
Qed.
Definition availR (R' : list run) : N := match R' with (S0, g) :: _ => g | _ => 0%N end.
Definition step6 (c : rcfg) : option rcfg :=
  let '(q, LL, s, RR) := c in
  match tm (q, s) with
  | None => None
  | Some (s', L, q') => let p := pop LL in Some (q', snd p, fst p, pushR s' 1 RR)
  | Some (s', R, q') => match popR RR with
                        | Some (b, R') => Some (q', pushn s' 1 LL, b, R')
                        | None => None end
  end.
Lemma step6_sound c c' r : step6 c = Some c' -> denoteF c r -[tm]-> denoteF c' r.
Proof.
  destruct c as [[[q LL] s] RR]. unfold step6.
  destruct (tm (q, s)) as [[[s' []] q']|] eqn:Ht; intro H; try discriminate.
  - injection H as <-. rewrite !denoteF_eq, pushR_den. rewrite (pop_den LL) at 1.
    exact (step_left (l := fst (pop LL) >> den (snd (pop LL)) 0inf) (r := den RR r) Ht).
  - destruct (popR RR) as [[b R']|] eqn:Ep; [|discriminate].
    replace c' with (q', pushn s' 1 LL, b, R') by congruence.
    rewrite !denoteF_eq, pushn_den. rewrite (popR_den RR b R' r Ep).
    exact (step_right (l := den LL 0inf) (r := b >> den R' r) Ht).
Qed.
Definition LBF (c c' : rcfg) (k : N) : Prop :=
  forall r, exists t, N.to_nat k <= t /\ denoteF c r -[tm]->> t / denoteF c' r.
Definition macro6 (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, (S1, Npos p) :: L', S1, RR) => Some ((C, L', S1, pushR S0 (Npos p) RR), (3 * Npos p)%N)
  | (C, (S0, Npos p) :: L', S0, RR) => Some ((C, L', S0, pushR S1 (Npos p) RR), Npos p)
  | _ => match step6 c with Some c' => Some (c', 1%N) | None => None end
  end.
Lemma macro6_sound c c' n : macro6 c = Some (c', n) -> LBF c c' n.
Proof.
  intros H r.
  assert (Hs : forall c0, step6 c0 = Some c' -> n = 1%N -> exists t, N.to_nat n <= t /\ denoteF c0 r -[tm]->> t / denoteF c' r).
  { intros c0 H1 H2. subst n. exists (S O). split; [reflexivity|].
    eapply multistep_S; [apply step6_sound; exact H1|apply multistep_0]. }
  destruct c as [[[q LL] s] RR].
  destruct q, s; unfold macro6 in H;
    try (destruct (step6 _) eqn:E; inversion H; subst; apply (Hs _ E); reflexivity).
  - destruct LL as [|[[] [|p]] L'];
      try (destruct (step6 _) eqn:E; inversion H; subst; apply (Hs _ E); reflexivity).
    apply Some_pair_inj in H. destruct H as [<- <-]. exists (N.to_nat (Npos p)). split; [lia|].
    rewrite !denoteF_eq. cbn [den]. rewrite pushR_den.
    apply (lin3w_wipe.chain (N.to_nat (Npos p)) (den L' 0inf) (den RR r)).
  - destruct LL as [|[[] [|p]] L'];
      try (destruct (step6 _) eqn:E; inversion H; subst; apply (Hs _ E); reflexivity).
    apply Some_pair_inj in H. destruct H as [<- <-]. exists (N.to_nat (3 * Npos p)). split; [lia|].
    rewrite !denoteF_eq. cbn [den]. rewrite pushR_den.
    rewrite N2Nat.inj_mul. change (N.to_nat 3) with 3.
    apply (lin3w_wipe.wipe (N.to_nat (Npos p)) (den L' 0inf) (den RR r)).
Qed.
Lemma lm_out_denF L0 n X T R2 r :
  denoteF (lm_out L0 n X T R2) r = cfgR (den L0 0inf) (N.to_nat n) X (tc T *> den R2 r).
Proof.
  unfold lm_out. rewrite denoteF_eq, cfgR_eq, den_app, rle_cells_den. cbn [den Str_app].
  rewrite Str_app_assoc. reflexivity.
Qed.
Lemma lm_inF LL RR n L0 X T R' r : left_split LL = Some (n, L0) ->
  strip (rle_cells (S0 :: flat X ++ tc T)) RR = Some R' ->
  denoteF ((C, LL, S1, RR) : rcfg) r = cfgR (den L0 0inf) (N.to_nat n) X (tc T *> den R' r).
Proof.
  intros H1 H2. apply strip_spec in H2. subst RR.
  rewrite denoteF_eq, cfgR_eq, (left_split_spec _ _ _ H1), den_app, rle_cells_den. cbn [Str_app].
  rewrite Str_app_assoc. reflexivity.
Qed.
Definition choose6 (Fm : fam) (s : N) (cs : nat) (R' : list run) : option (N * (list nat * tailT) * N) :=
  let g := availR R' in refine5 4 Fm s g (N.min s (g / 3)) cs.
Definition try_jump6 (n : N) (L0 : list run) (Dg : list nat) (X : list rt) (T : tailT) (R' : list run)
  : option (rcfg * N) :=
  if (24 <=? availR R')%N then
  match decode Dg T with
  | Some (Fm, s) =>
    if (0 <? s)%N then if famOKb Fm then if (s <=? maxSN Fm)%N then
    let PS := phiFN Fm s in
    if list_nat_eqb Dg (fst PS) then if tail_eqb T (snd PS) then
      match choose6 Fm s (cellsP PS) R' with
      | Some (k, PSk, u) =>
        if (k <=? s)%N then
          match restR R' u with
          | Some R2 => Some (lm_out L0 (n + 3 * k) (enc (fst PSk)) (snd PSk) R2, k)
          | None => None
          end
        else None
      | None => None
      end
    else None else None else None else None else None
  | None => None
  end
  else None.
Lemma try_jump6_sound n L0 Dg T R' c' k r :
  try_jump6 n L0 Dg (enc Dg) T R' = Some (c', k) ->
  exists t, N.to_nat k <= t /\ cfgR (den L0 0inf) (N.to_nat n) (enc Dg) (tc T *> den R' r) -[tm]->> t / denoteF c' r.
Proof.
  unfold try_jump6. destruct (24 <=? availR R')%N; [|discriminate].
  destruct (decode Dg T) as [[Fm s]|]; [|discriminate].
  destruct (0 <? s)%N; [|discriminate].
  destruct (famOKb Fm) eqn:E0; [|discriminate]. apply famOKb_sound in E0.
  destruct (s <=? maxSN Fm)%N eqn:E1; [|discriminate]. apply N.leb_le in E1.
  destruct (list_nat_eqb Dg (fst (phiFN Fm s))) eqn:E2; [|discriminate]. apply list_nat_eqb_eq in E2.
  destruct (tail_eqb T (snd (phiFN Fm s))) eqn:E3; [|discriminate]. apply tail_eqb_eq in E3.
  unfold choose6.
  destruct (refine5 4 Fm s (availR R') (N.min s (availR R' / 3)) (cellsP (phiFN Fm s))) as [[[k0 PSk] u]|] eqn:Ec;
    [|discriminate].
  apply refine5_spec in Ec. destruct Ec as [-> ->].
  rewrite <- usedFN_from.
  destruct (k0 <=? s)%N eqn:E4; [|discriminate]. apply N.leb_le in E4.
  destruct (restR R' (usedFN Fm s k0)) as [R2|] eqn:E5; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  apply (restR_spec _ _ _ r) in E5. rewrite E5, lm_out_denF, E2, E3.
  destruct (phi_jump_N Fm s k0 (usedFN Fm s k0) (den L0 0inf) (N.to_nat n) (den R2 r) E0 E1 E4 (N.le_refl _))
    as (t & Ht & Hm).
  rewrite N.sub_diag in Hm. cbn [N.to_nat lpow Str_app] in Hm.
  exists t. split; [exact Ht|].
  replace (N.to_nat (n + 3 * k0)) with (3 * N.to_nat k0 + N.to_nat n) by lia. exact Hm.
Qed.
Definition try_round6 (n : N) (L0 : list run) (X : list rt) (T : tailT) (R' : list run) : option (rcfg * N) :=
  match roundT X T with
  | Some (Y, T', c) =>
    match restR R' (N.of_nat c) with
    | Some R2 => Some (lm_out L0 (n + 3) Y T' R2, 1%N)
    | None => None
    end
  | None => None
  end.
Lemma try_round6_sound n L0 X T R' c' k r :
  try_round6 n L0 X T R' = Some (c', k) ->
  exists t, N.to_nat k <= t /\ cfgR (den L0 0inf) (N.to_nat n) X (tc T *> den R' r) -[tm]->> t / denoteF c' r.
Proof.
  unfold try_round6. destruct (roundT X T) as [[[Y T'] c]|] eqn:E1; [|discriminate].
  destruct (restR R' (N.of_nat c)) as [R2|] eqn:E2; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  apply (restR_spec _ _ _ r) in E2. rewrite Nat2N.id in E2. rewrite E2, lm_out_denF.
  destruct (roundT_steps X T Y T' c (den L0 0inf) (N.to_nat n) (den R2 r) E1) as (t & Ht & Hm).
  exists t. split; [exact Ht|]. replace (N.to_nat (n + 3)) with (3 + N.to_nat n) by lia. exact Hm.
Qed.
Definition at_lmoment6 (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL, parse RR with
    | Some (n, L0), Some (Dg, T) =>
      let X := enc Dg in
      match strip (rle_cells (S0 :: flat X ++ tc T)) RR with
      | Some R' =>
        match try_jump6 n L0 Dg X T R' with
        | Some r => Some r
        | None => try_round6 n L0 X T R'
        end
      | None => None
      end
    | _, _ => None
    end
  | _ => None
  end.
Lemma at_lmoment6_sound c c' k : at_lmoment6 c = Some (c', k) -> LBF c c' k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [at_lmoment6]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse RR) as [[Dg T]|]; [|discriminate].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [R'|] eqn:E2; [|discriminate].
  intros H r. pose proof (lm_inF LL RR n L0 (enc Dg) T R' r E1 E2) as HE.
  unfold denoteF at 1. unfold denoteF at 1 in HE. rewrite HE. revert H.
  destruct (try_jump6 n L0 Dg (enc Dg) T R') as [[c1 k1]|] eqn:E3.
  - intro H. apply Some_pair_inj in H. destruct H as [<- <-]. apply (try_jump6_sound _ _ _ _ _ _ _ _ E3).
  - intro H. apply (try_round6_sound _ _ _ _ _ _ _ _ H).
Qed.
Definition walk_move6 (c : rcfg) : option (rcfg * N) :=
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
          Some ((C, napp (stack_runs K') Lrest, S1, napp (rle_cells (S0 :: flat W')) (pushR S0 (a - 2) Rr)), 0%N)
        | None => None
        end
      end
    else None
  | _ => None
  end.
Lemma walk_move6_sound c c' k : walk_move6 c = Some (c', k) -> LBF c c' k.
Proof.
  destruct c as [[[q LL] s] RR].
  destruct q; try discriminate. destruct s; try discriminate.
  destruct RR as [|[[] a] Rr]; cbn [walk_move6]; try discriminate.
  destruct (2 <=? a)%N eqn:Ea; [|discriminate]. apply N.leb_le in Ea.
  destruct (parse_stack LL) as [|t0 K0] eqn:EK; [discriminate|].
  destruct (strip (stack_runs (t0 :: K0)) LL) as [Lrest|] eqn:ES; [|discriminate].
  set (W := [Tp]).
  destruct (lin3w_wipe.walk2 (t0 :: K0) W) as [K' W'] eqn:EW.
  intros H r. apply Some_pair_inj in H. destruct H as [<- <-].
  apply strip_spec in ES.
  assert (HW : lin3w_wipe.startsPO' W = true) by reflexivity.
  set (Rr' := pushR S0 (a - 2) Rr).
  pose proof (lin3w_wipe.walk2_sound (t0 :: K0) W (den Lrest 0inf) (den Rr' r) HW) as H1.
  rewrite EW in H1. cbn [fst snd] in H1.
  apply multistep_evstep_iff in H1. destruct H1 as [n H1].
  exists n. split; [cbn; lia|].
  unfold lin3w_wipe.CHr in H1.
  rewrite !denoteF_eq, !napp_den, ES, !stack_runs_den, den_app, rle_cells_den.
  match goal with |- context [den (?h :: Rr) ?z] =>
    assert (E : den (h :: Rr) z = S0 >> flat W *> den Rr' z) end.
  { unfold Rr'. rewrite pushR_den. cbn [den flat flat_map rc app Str_app].
    replace (N.to_nat a) with (S (S (N.to_nat (a - 2)))) by lia. reflexivity. }
  rewrite !rs_flat in H1.
  assert (H1' : (C, (ls (den Lrest 0inf) (t0 :: K0), S1, S0 >> flat W *> den Rr' r)) -[tm]->> n /
                (C, (ls (den Lrest 0inf) K', S1, (S0 :: flat W') *> den Rr' r))) by exact H1.
  rewrite <- E in H1'. exact H1'.
Qed.
Definition move6 (c : rcfg) : option (rcfg * N) :=
  match at_lmoment6 c with
  | Some r => Some r
  | None => match walk_move6 c with Some r => Some r | None => macro6 c end
  end.
Lemma move6_sound c c' k : move6 c = Some (c', k) -> LBF c c' k.
Proof.
  unfold move6. destruct (at_lmoment6 c) as [[c1 k1]|] eqn:E.
  - intro H. apply Some_pair_inj in H. destruct H as [<- <-]. apply at_lmoment6_sound. exact E.
  - destruct (walk_move6 c) as [[c1 k1]|] eqn:EW.
    + intro H. apply Some_pair_inj in H. destruct H as [<- <-]. apply walk_move6_sound. exact EW.
    + apply macro6_sound.
Qed.
Definition stepM6 (x : rcfg * N) : rcfg * N :=
  let '(c, t) := x in match move6 c with Some (c', n) => (c', (t + n)%N) | None => (c, t) end.
Definition reachF (c : rcfg) (x : rcfg * N) : Prop := LBF c (fst x) (snd x).
Lemma reachF_step c x : reachF c x -> reachF c (stepM6 x).
Proof.
  destruct x as [c1 t]. intros H r. destruct (H r) as (k & Hk & H1). cbn [snd fst] in *. unfold stepM6.
  destruct (move6 c1) as [[c2 n]|] eqn:E.
  - destruct (move6_sound _ _ _ E r) as (k2 & Hk2 & H2).
    exists (k + k2). cbn [fst snd]. split; [lia|]. eapply multistep_trans; [exact H1|exact H2].
  - exists k. split; assumption.
Qed.
Lemma reachF_iterP c p : forall x, reachF c x -> reachF c (iterP p stepM6 x).
Proof.
  induction p as [p IH|p IH|]; intros x H; cbn [iterP].
  - apply reachF_step. apply IH, IH, H.
  - apply IH, IH, H.
  - apply reachF_step, H.
Qed.
Definition sim6 (p : positive) (c : rcfg) : rcfg * N := iterP p stepM6 (c, 0%N).
Theorem sim6_sound p c c' n : sim6 p c = (c', n) ->
  forall r, exists t, N.to_nat n <= t /\ denoteF c r -[tm]->> t / denoteF c' r.
Proof.
  intro H. assert (R0 : reachF c (c, 0%N)).
  { intro r. exists O. split; [reflexivity|apply multistep_0]. }
  pose proof (reachF_iterP c p _ R0) as R1. unfold sim6 in H. rewrite H in R1. exact R1.
Qed.

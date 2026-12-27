(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure.
From L3 Require lin3b2_sim.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3b2_dec.
Import lin3t_round lin3k_phi lin3b1_jump.
Local Open Scope nat_scope.
Definition pair_of (hi lo : nat) : option ps :=
  match hi, lo with
  | 1, 0 => Some pA | 1, 1 => Some pB | 1, 2 => Some pBp
  | 0, 0 => Some pC | 0, 1 => Some pD | 0, 2 => Some pDp | _, _ => None
  end.
Fixpoint pairs (D : list nat) : option (list ps) :=
  match D with
  | [] => Some []
  | a :: b :: D' => match pair_of a b, pairs D' with Some x, Some w => Some (x :: w) | _, _ => None end
  | _ => None
  end.
Fixpoint rho_rev (w : list ps) : N * N :=
  match w with
  | [] => (0%N, 1%N)
  | x :: w' =>
      let '(r, l) := rho_rev w' in
      let r' := (match x with
                | pDp => 0 | pD => 1 + r | pC => l + 1 + r | pBp => 2 * l + 1
                | pB => 2 * l + 2 + r | pA => 3 * l + 2 + r end)%N in
      (r', 4 * l + 1)%N
  end.
Definition rho_of (w : list ps) : N * N := rho_rev w.
Definition tail_lo (T : tailT) : option nat :=
  match T with t11 => Some 0 | t011 => Some 1 | t0011 => Some 2 | _ => None end.
Definition odd_s (h : nat) (r l : N) : N := match h with 2 => 0%N | 1 => (r + 1)%N | _ => (r + l + 1)%N end.
Definition decode (D : list nat) (T : tailT) : option (fam * N) :=
  match D with
  | 2 :: D' =>
    match tail_lo T with
    | None =>
      match rev D' with
      | 0 :: RR =>
        let B := rev RR in
        if Nat.even (length B) then
          match pairs B with Some w => Some (FE (length w) T, fst (rho_of w)) | None => None end
        else match B with
             | h :: B' => match pairs B' with
                          | Some w => let '(r, l) := rho_of w in Some (FO (length w) T, odd_s h r l)
                          | None => None end
             | [] => None end
      | _ => None
      end
    | Some lo =>
      match rev D' with
      | hl :: RR =>
        let B := rev RR in
        if Nat.even (length B) then
          match pairs (B ++ [hl; lo]) with Some w => Some (FVE (length w), fst (rho_of w)) | None => None end
        else match B with
             | h :: B' => match pairs (B' ++ [hl; lo]) with
                          | Some w => let '(r, l) := rho_of w in Some (FVO (length w), odd_s h r l)
                          | None => None end
             | [] => None end
      | [] => None
      end
    end
  | _ => None
  end.
End lin3b2_dec.

Module lin3b2_fast.
Import lin3t_round lin3k_phi lin3b1_jump.
Definition cellsP (PS : list nat * tailT) : nat := (rl (enc (fst PS)) + tlen (snd PS))%nat.
Lemma usedFN_from Fm s k : usedFN Fm s k = (3 * k + N.of_nat (cellsP (phiFN Fm (s - k))) - N.of_nat (cellsP (phiFN Fm s)))%N.
Proof. reflexivity. Qed.
Lemma famOKb_sound Fm : famOKb Fm = true -> famOK Fm.
Proof.
  destruct Fm; cbn [famOKb famOK]; intro H.
  - apply orb_prop in H as [H|H]; apply tail_eqb_eq in H; auto.
  - apply orb_prop in H as [H|H]; apply tail_eqb_eq in H; auto.
  - apply Nat.leb_le. assumption.
  - apply Nat.leb_le. assumption.
Qed.
Fixpoint list_nat_eqb (a b : list nat) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => Nat.eqb x y && list_nat_eqb a' b'
  | _, _ => false
  end.
Fixpoint refine5 (fuel : nat) (Fm : fam) (s g k : N) (cs : nat) : option (N * (list nat * tailT) * N) :=
  match fuel with
  | O => None
  | S f => if (k =? 0)%N then None else
           let PS := phiFN Fm (s - k) in
           let u := (3 * k + N.of_nat (cellsP PS) - N.of_nat cs)%N in
           if (u <=? g)%N then Some (k, PS, u) else refine5 f Fm s g (k - ((u - g) / 3 + 1)) cs
  end.
Lemma refine5_spec fuel : forall Fm s g k cs k' PS u, refine5 fuel Fm s g k cs = Some (k', PS, u) ->
  PS = phiFN Fm (s - k') /\ u = (3 * k' + N.of_nat (cellsP PS) - N.of_nat cs)%N.
Proof.
  induction fuel as [|f IH]; intros Fm s g k cs k' PS u H; cbn [refine5] in H; [discriminate|].
  destruct (k =? 0)%N; [discriminate|].
  destruct (_ <=? g)%N; [|eapply IH; exact H].
  injection H as <- <- <-. split; reflexivity.
Qed.
Lemma list_nat_eqb_eq a b : list_nat_eqb a b = true -> a = b.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. subst. f_equal. apply IH. exact H2.
Qed.
End lin3b2_fast.

Module lin3b2_walk.
Import Individual62 ES_v3 lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3b2_sim List Arith Lia NArith PArith Bool ListNotations.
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
End lin3b2_walk.

Module lin3t_lang.
Lemma zeros_split c d (r : side) : [0]^^(c + d) *> r = [0]^^c *> [0]^^d *> r.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.
End lin3t_lang.

Module lin3c7_ovf.
Import lin3r_rules lin3r_round lin3t_round lin3c0_closure.
Definition WS (K : list nat) (os : list (nat * obj)) : Q * tape := CHr 0inf K [Tp] (objR os).
Definition fwp (A : list nat) : list rt := lin3w_episodes.fw A [Tp].
Definition XP := lin3w_episodes.XP.
Definition LEst (os : list (nat * obj)) : Q * tape := Mst [] 156 XP t1 os.
Lemma last_split (A : list nat) : A <> [] -> A = removelast A ++ [last A O].
Proof. intro H. apply app_removelast_last. exact H. Qed.
Lemma WS_train A os : A <> [] -> Forall (le 2) A -> LEMIN <= last A O ->
  WS A os -[tm]->+ LEst ((last A O - 220, Obj 3 (tl0 (fwp (removelast A))) tE) :: os).
Proof.
  intros HA HF Ht. set (t := last A O) in *. unfold NBOT, LEMIN in *.
  assert (HF' : Forall (le 2) (removelast A)).
  { rewrite (last_split A HA) in HF. apply Forall_app in HF. tauto. }
  pose proof (lin3w_episodes.stack_to_leftend_P (removelast A) t [Tp] (objR os) HF' eq_refl ltac:(unfold LEMIN in Ht; lia)) as H.
  assert (Heq : [1] *> [0]^^(t - 221) *> rs (T1 :: tl0 (lin3w_episodes.fw (removelast A) [Tp])) (objR os) =
     tc t1 *> objR ((t - 220, Obj 3 (tl0 (fwp (removelast A))) tE) :: os)).
  { replace (t - 220) with (S (t - 221)) by lia. cbn [objR tc rs rc Str_app app lpow].
    rewrite (zeros_snoc (t - 221)). reflexivity. }
  rewrite Heq in H.
  unfold WS. replace A with (removelast A ++ [t]) at 1 by (symmetry; apply last_split; exact HA).
  exact H.
Qed.
End lin3c7_ovf.

Module lin3d1_sim6.
Import Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_dec lin3b2_sim lin3b2_walk lin3b2_fast List
 Arith Lia NArith PArith Bool ListNotations.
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
End lin3d1_sim6.

Module lin3d1_cycle.
Import Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b2_rle lin3b2_sim lin3b2_walk lin3c0_closure lin3c7_ovf lin3d1_sim6 List
 Arith Lia NArith PArith Bool ListNotations.
Definition KA_N : list N := [2;580281974;2;539584118;2;537040502;2;536881526;2;536871590;2;516174180]%N.
Definition TB_N : list N := [2;526018166;2;536192630;2;536828534;2;536868278;2;536870762;2;516174117]%N.
Definition tA : N := 516174117%N.
Definition tB : N := 516174180%N.
Fixpoint stack_runsN (K : list N) : list run :=
  match K with [] => [] | t :: K' => (S0, 1%N) :: (S1, t) :: stack_runsN K' end.
Lemma stack_runsN_den K L : den (stack_runsN K ++ L) 0inf = ls (den L 0inf) (map N.to_nat K).
Proof. induction K as [|t K IH]; [reflexivity|]. cbn [stack_runsN app den ls map]. rewrite IH. reflexivity. Qed.
Fixpoint trB (B : list N) : list run :=
  match B with
  | [] => []
  | t :: B' => if N.eqb t 2 then (S1, 3%N) :: trB B' else (S0, (t - 2)%N) :: (S1, 3%N) :: trB B'
  end.
Lemma map_snoc_N (K : list N) t : map N.to_nat (K ++ [t]) = map N.to_nat K ++ [N.to_nat t].
Proof. rewrite map_app. reflexivity. Qed.
Lemma tl0_fw_trB (KN : list N) : Forall (fun t => (2 <= t)%N) KN -> forall W r,
  rs (tl0 (lin3w_episodes.fw (map N.to_nat KN) W)) r = den (trB (rev KN)) (rs (tl0 W) r).
Proof.
  induction KN as [|t KN IH] using rev_ind; intros HF W r; [reflexivity|].
  apply Forall_app in HF. destruct HF as [HF Ht]. inversion Ht as [|? ? Ht2 _]; subst.
  rewrite map_snoc_N, lin3w_episodes.fw_snoc, rev_app_distr. cbn [rev app trB].
  unfold wstep. destruct (N.eqb_spec t 2) as [->|Hne].
  - change (N.to_nat 2 - 2) with O. change (N.to_nat 3) with 3.
    cbn [repeat app tl0 rs rc]. rewrite IH by exact HF. reflexivity.
  - destruct (N.to_nat t - 2) as [|m] eqn:Em; [lia|].
    cbn [repeat app tl0]. rewrite rs_repP. cbn [rs rc]. rewrite IH by exact HF. cbn [den].
    replace (N.to_nat (t - 2)) with (S m) by lia. change (N.to_nat 3) with 3.
    cbn [Str_app lpow app]. rewrite lin3w_episodes.zeros_snoc'. reflexivity.
Qed.
Lemma fwp_app (A B : list nat) : fwp (A ++ B) = lin3w_episodes.fw B (fwp A).
Proof. unfold fwp, lin3w_episodes.fw. rewrite fold_left_app. reflexivity. Qed.
Lemma Forall_le2_N (KN : list N) : Forall (fun t => (2 <= t)%N) KN -> Forall (le 2) (map N.to_nat KN).
Proof. intro H. induction H as [|t KN Ht _ IH]; constructor; [lia | exact IH]. Qed.
Lemma KA_ge2 : Forall (fun t => (2 <= t)%N) KA_N.   Proof. repeat constructor; lia. Qed.
Lemma KA_rl_ge2 : Forall (fun t => (2 <= t)%N) (@removelast N KA_N).   Proof. repeat constructor; lia. Qed.
Definition RR0B : list run := [(S0, (tB - 220)%N); (S1, 3%N)] ++ trB (rev (@removelast N KA_N)).
Definition RR0A : list run := [(S0, (tA - 220)%N); (S1, 3%N)] ++ trB (rev (@removelast N TB_N)).
Definition LBin (W : N) : rcfg := lm_out [] 156 XP t1 (RR0B ++ [(S0, W)]).
Lemma map_removelast (KN : list N) : map N.to_nat (removelast KN) = removelast (map N.to_nat KN).
Proof.
  induction KN as [|a [|b KN] IH]; [reflexivity|reflexivity|].
  change (removelast (a :: b :: KN)) with (a :: removelast (b :: KN)).
  change (map N.to_nat (a :: b :: KN)) with (N.to_nat a :: map N.to_nat (b :: KN)).
  cbn [map]. rewrite IH. reflexivity.
Qed.
Lemma arrival_eq (KN : list N) (t : N) RR0 Atop os :
  Forall (fun t => (2 <= t)%N) (removelast KN) -> (220 <= t)%N ->
  RR0 = [(S0, (t - 220)%N); (S1, 3%N)] ++ trB (rev (removelast KN)) ->
  LEst ((N.to_nat t - 220, Obj 3 (tl0 (fwp (Atop ++ map N.to_nat (removelast KN)))) tE) :: os)
  = denoteF (lm_out [] 156 XP t1 RR0) (rs (tl0 (fwp Atop)) (objR os)).
Proof.
  intros HF Ht ->. rewrite lm_out_denF. unfold LEst, Mst. cbn [objR tc app Str_app].
  rewrite fwp_app, (tl0_fw_trB _ HF). cbn [den].
  rewrite N2Nat.inj_sub. change (N.to_nat 220) with 220. change (N.to_nat 3) with 3. change (N.to_nat 156) with 156.
  reflexivity.
Qed.
Lemma last_app' {A} (l l' : list A) d : l' <> [] -> last (l ++ l') d = last l' d.
Proof.
  intro H. induction l as [|a l IH]; [reflexivity|].
  cbn [app]. rewrite <- IH. destruct (l ++ l') eqn:E; [|reflexivity].
  apply app_eq_nil in E. tauto.
Qed.
Lemma last_KA : last (map N.to_nat KA_N) O = N.to_nat tB.  Proof. reflexivity. Qed.
Theorem arrive_KA Atop os : Forall (le 2) Atop ->
  WS (Atop ++ map N.to_nat KA_N) os -[tm]->+ denoteF (lm_out [] 156 XP t1 RR0B) (rs (tl0 (fwp Atop)) (objR os)).
Proof.
  intro HA. pose proof (WS_train (Atop ++ map N.to_nat KA_N) os) as H.
  rewrite last_app' in H by discriminate. rewrite removelast_app in H by discriminate.
  rewrite last_KA, <- map_removelast in H.
  rewrite <- (arrival_eq KA_N tB RR0B Atop os KA_rl_ge2 ltac:(unfold tB; lia) eq_refl).
  apply H.
  - intro E. apply app_eq_nil in E. destruct E as [_ E]. discriminate.
  - apply Forall_app. split; [exact HA|]. apply Forall_le2_N, KA_ge2.
  - unfold LEMIN, tB. lia.
Qed.
Lemma sim6_plus p c c' n : sim6 p c = (c', n) -> (1 <= n)%N -> forall r, denoteF c r -[tm]->+ denoteF c' r.
Proof.
  intros H Hn r. destruct (sim6_sound p c c' n H r) as (t & Ht & H1).
  destruct t as [|t]; [lia|]. eapply multistep_progress. exact H1.
Qed.
Lemma den_W (RR : list run) (W : N) r : den (RR ++ [(S0, W)]) r = den RR ([0]^^(N.to_nat W) *> r).
Proof. rewrite den_app. reflexivity. Qed.
Fixpoint run_eqb (a b : list run) : bool :=
  match a, b with
  | [], [] => true
  | (x, n) :: a', (y, m) :: b' => sym_eqb x y && N.eqb n m && run_eqb a' b'
  | _, _ => false
  end.
Lemma run_eqb_eq a : forall b, run_eqb a b = true -> a = b.
Proof.
  induction a as [|[x n] a IH]; intros [|[y m] b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply sym_eqb_true in H1. apply N.eqb_eq in H2. subst. f_equal. apply IH. exact H3.
Qed.
Lemma norm_den A B r : run_eqb (napp A []) (napp B []) = true -> den A r = den B r.
Proof.
  intro H. apply run_eqb_eq in H.
  rewrite <- (app_nil_r A), <- (app_nil_r B), <- !napp_den, H. reflexivity.
Qed.
Definition RRtr : list run := [(S0, 363226740); (S1, 6); (S0, 134217726); (S1, 6); (S0, 33554430); (S1, 6);
  (S0, 8388606); (S1, 6); (S0, 2097150); (S1, 6); (S0, 524286); (S1, 6); (S0, 131070); (S1, 6); (S0, 32766); (S1, 6);
  (S0, 8190); (S1, 6); (S0, 2046); (S1, 6); (S0, 510); (S1, 6); (S0, 126); (S1, 6); (S0, 30); (S1, 6); (S0, 6);
  (S1, 12); (S0, 1); (S1, 2)]%N.
Definition RRAf : list run := [(S0, 516173897); (S1, 6); (S0, 536870760); (S1, 6); (S0, 536868276); (S1, 6);
  (S0, 536828532); (S1, 6); (S0, 536192628); (S1, 6); (S0, 526018164); (S1, 6)]%N ++ RRtr.
Definition XA : list rt := enc ([2; 1; 1; 1; 1; 0; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1;
  0; 1; 0; 1; 0; 0; 0; 1; 0; 0; 0; 1; 0; 0; 0; 1; 0; 0; 0; 1; 0; 1; 2; 1; 0; 1; 2; 1; 0; 0; 0; 2; 0]%nat).
Definition nA : N := 484302200%N.
Lemma RRAf_norm : run_eqb (napp (RR0A ++ RRtr) []) (napp RRAf []) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cycBfull_sim : sim6 5654 (LBin 484302324) = (lm_out [] 156 XP t1 RRAf, 12437127550%N).
Proof. vm_compute. reflexivity. Qed.
Definition LAfull (W : N) : rcfg := lm_out [] 156 XP t1 (RR0A ++ RRtr ++ [(S0, W)]).
Definition EAout (W : N) : rcfg := lm_out (stack_runsN KA_N) nA XA tE [(S0, W)].
Lemma cycAfull_sim : sim6 6067 (LAfull 10) = (EAout 6, 1243718341%N).
Proof. vm_compute. reflexivity. Qed.
Theorem cycB_full r :
  denoteF (lm_out [] 156 XP t1 RR0B) ([0]^^(N.to_nat 484302324) *> r) -[tm]->+
  denoteF (lm_out [] 156 XP t1 RR0A) (den RRtr r).
Proof.
  pose proof (sim6_plus _ _ _ _ cycBfull_sim ltac:(lia) r) as H.
  unfold LBin in H. rewrite !lm_out_denF in H. rewrite !lm_out_denF. rewrite den_W in H.
  rewrite <- den_app, (norm_den (RR0A ++ RRtr) RRAf r RRAf_norm). exact H.
Qed.
Theorem cycA_full r :
  denoteF (lm_out [] 156 XP t1 RR0A) (den RRtr ([0]^^10 *> r)) -[tm]->+
  cfgR (ls 0inf (map N.to_nat KA_N)) (N.to_nat nA) XA (tc tE *> [0]^^6 *> r).
Proof.
  pose proof (sim6_plus _ _ _ _ cycAfull_sim ltac:(lia) r) as H.
  unfold LAfull, EAout in H. rewrite !lm_out_denF in H. rewrite lm_out_denF.
  rewrite !den_app in H. cbn [den] in H.
  rewrite <- (app_nil_r (stack_runsN KA_N)), stack_runsN_den in H. exact H.
Qed.
End lin3d1_cycle.

Module lin3d20_drift.
Import lin3b2_rle lin3d1_cycle.
Fixpoint flatR (RR : list run) : list Sym :=
  match RR with [] => [] | (b, k) :: R' => repeat b (N.to_nat k) ++ flatR R' end.
Fixpoint rlenN (RR : list run) : N := match RR with [] => 0%N | (_, k) :: R' => (k + rlenN R')%N end.
Lemma lpow_repeat (b : Sym) k : [b]^^k = repeat b k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat]. rewrite <- IH. reflexivity. Qed.
Lemma den_flat RR : forall r, den RR r = flatR RR *> r.
Proof.
  induction RR as [|[b k] RR IH]; intro r; [reflexivity|].
  cbn [den flatR]. rewrite IH, Str_app_assoc, lpow_repeat. reflexivity.
Qed.
Lemma flatR_len RR : N.of_nat (length (flatR RR)) = rlenN RR.
Proof.
  induction RR as [|[b k] RR IH]; [reflexivity|]. cbn [flatR rlenN].
  rewrite length_app, repeat_length, Nat2N.inj_add, IH, N2Nat.id. reflexivity.
Qed.
Lemma rlen_B : (rlenN RR0B + 484302324 + 48 = rlenN (RR0A ++ RRtr))%N.
Proof. vm_compute. reflexivity. Qed.
End lin3d20_drift.

Module lin3d24_leftend.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3b2_sim lin3c0_closure lin3c7_ovf lin3d1_sim6 lin3d1_cycle.
Ltac nlia := change (@length Sym) with (@length sym) in *; lia.
Definition Frame (c : Q * tape) (w : nat) (r : side) : Prop :=
  exists q W h R, c = (q, (W *> 0inf, h, R *> r)) /\ W <> [] /\ last W S0 = S1 /\ length W + 1 + length R = w.
Fixpoint lsw (K : list nat) : list sym := match K with [] => [] | t :: K' => [S0] ++ [S1]^^t ++ lsw K' end.
Fixpoint Lc (K : list nat) : nat := match K with [] => 0 | t :: K' => S (t + Lc K') end.
Lemma Lc_app A B : Lc (A ++ B) = Lc A + Lc B.
Proof. induction A as [|t A IH]; [reflexivity|]. cbn. rewrite IH. lia. Qed.
Lemma ls_lsw l K : ls l K = lsw K *> l.
Proof. induction K as [|t K IH]; [reflexivity|]. cbn [ls lsw]. rewrite !Str_app_assoc, IH. reflexivity. Qed.
Lemma len_lpow {A} (l : list A) n : length (l ^^ n) = n * length l.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [lpow]. rewrite length_app, IH. lia. Qed.
Lemma len_lsw K : length (lsw K) = Lc K.
Proof.
  induction K as [|t K IH]; [reflexivity|].
  change (lsw (t :: K)) with ([S0] ++ [S1]^^t ++ lsw K). rewrite !length_app, len_lpow, IH. cbn [Lc length]. lia.
Qed.
Lemma lsw_nonnil K t : lsw (K ++ [S t]) <> [].
Proof. intro E. apply (f_equal (@length sym)) in E. rewrite len_lsw, Lc_app in E. cbn in E. lia. Qed.
Lemma last_ones n : last ([S1]^^(S n)) S0 = S1.
Proof. induction n as [|n IH]; [reflexivity|]. change ([S1]^^(S (S n))) with ([S1] ++ [S1]^^(S n)).
  rewrite last_app' by (cbn; discriminate). exact IH. Qed.
Lemma lsw_app A B : lsw (A ++ B) = lsw A ++ lsw B.
Proof. induction A as [|t A IH]; [reflexivity|]. cbn [app lsw]. rewrite IH, !app_assoc. reflexivity. Qed.
Lemma last_lsw K t : last (lsw (K ++ [S t])) S0 = S1.
Proof. rewrite lsw_app. cbn [lsw]. rewrite app_nil_r, last_app' by (cbn; discriminate).
  rewrite last_app' by (cbn; discriminate). apply last_ones. Qed.
Theorem Frame_cfgR K n X (w : list sym) r : (exists K0 t, K = K0 ++ [S t]) \/ (K = [] /\ 1 <= n) ->
  Frame (cfgR (ls 0inf K) n X (w *> r)) (Lc K + n + 4 + length (flat X) + length w) r.
Proof.
  intro HK. rewrite cfgR_eq. unfold base. rewrite ls_lsw.
  exists C, ([S0; S0] ++ [S1]^^n ++ lsw K), S1, ([S0] ++ flat X ++ w). split; [|split; [|split]].
  - cbn [Str_app]. rewrite !Str_app_assoc. reflexivity.
  - discriminate.
  - destruct HK as [(K0 & t & ->) | (-> & Hn)].
    + rewrite !app_assoc, last_app' by apply lsw_nonnil.
      apply last_lsw.
    + cbn [lsw]. rewrite app_nil_r. destruct n as [|n]; [lia|].
      rewrite last_app' by (cbn; discriminate). apply last_ones.
  - rewrite !length_app, len_lpow, len_lsw. cbn. nlia.
Qed.
Theorem Frame_WS K os : (exists K0 t, K = K0 ++ [S t]) -> Frame (WS K os) (Lc K + 3) (objR os).
Proof.
  intros (K0 & t & ->). unfold WS, CHr. rewrite ls_lsw. cbn [rs rc].
  exists C, (lsw (K0 ++ [S t])), S1, [S0; S0]. split; [|split; [|split]].
  - reflexivity.
  - apply lsw_nonnil.
  - apply last_lsw.
  - rewrite len_lsw. cbn. nlia.
Qed.
Definition PT (W : list rt) : Prop := exists W', W = Tp :: W' \/ W = T1 :: W'.
Lemma len_flat_tl0 W : PT W -> length (flat W) = S (length (flat (tl0 W))).
Proof. intros (W' & [-> | ->]); reflexivity. Qed.
Lemma PT_wstep t W : PT (wstep t W).
Proof. unfold wstep. destruct (t - 2) as [|k]; cbn [repeat app]; eexists; [right | left]; reflexivity. Qed.
Lemma len_flat_wstep t W : 2 <= t -> PT W -> length (flat (wstep t W)) = t + 1 + length (flat W).
Proof.
  intros Ht HW.
  assert (E : forall k, length (flat (repeat Tp k)) = k)
    by (induction k as [|k IH]; [reflexivity | unfold flat in *; cbn [repeat flat_map rc app length]; nlia]).
  rewrite (len_flat_tl0 W HW). unfold wstep, flat. rewrite flat_map_app, length_app.
  cbn [flat_map rc app length]. fold (flat (repeat Tp (t - 2))). fold (flat (tl0 W)). rewrite E. nlia.
Qed.
Lemma len_fw A : forall W, Forall (le 2) A -> PT W ->
  length (flat (tl0 (lin3w_episodes.fw A W))) = Lc A + length (flat (tl0 W)).
Proof.
  induction A as [|t A IH]; intros W HA HW; [reflexivity|]. inversion HA as [|? ? Ht HA']; subst.
  change (lin3w_episodes.fw (t :: A) W) with (lin3w_episodes.fw A (wstep t W)).
  rewrite (IH _ HA' (PT_wstep t W)).
  pose proof (len_flat_wstep t W Ht HW) as H1. pose proof (len_flat_tl0 _ (PT_wstep t W)) as H2.
  pose proof (len_flat_tl0 _ HW) as H3. cbn [Lc]. nlia.
Qed.
Theorem cells_tl0_fwp A : Forall (le 2) A -> length (flat (tl0 (fwp A))) = Lc A.
Proof. intro HA. unfold fwp. rewrite (len_fw A [Tp] HA ltac:(exists (@nil rt); left; reflexivity)). cbn. nlia. Qed.
Definition KA := map N.to_nat KA_N.
Definition Aarr (r : side) : Q * tape := denoteF (lm_out [] 156 XP t1 RR0A) (lin3b2_rle.den RRtr r).
Definition Bin (r : side) : Q * tape := denoteF (lm_out [] 156 XP t1 RR0B) ([0]^^(N.to_nat 484302324) *> r).
Definition XAcfg (r : side) : Q * tape := cfgR (ls 0inf KA) (N.to_nat nA) XA (tc tE *> [0]^^6 *> r).
Definition Barr (Atop : list nat) (os : list (nat * obj)) : Q * tape :=
  denoteF (lm_out [] 156 XP t1 RR0B) (rs (tl0 (fwp Atop)) (objR os)).
Definition rl (RR : list run) : nat := N.to_nat (lin3d20_drift.rlenN RR).
Lemma len_flatR RR : length (lin3d20_drift.flatR RR) = rl RR.
Proof. unfold rl. rewrite <- lin3d20_drift.flatR_len. nlia. Qed.
Definition wA : nat := 156 + 4 + length (flat XP) + 1 + rl RR0A + rl RRtr.
Definition wX : nat := Lc KA + N.to_nat nA + 4 + length (flat XA) + 6.
Definition wW (Atop : list nat) : nat := Lc (Atop ++ KA) + 3.
Definition wB (Atop : list nat) : nat := 156 + 4 + length (flat XP) + 1 + rl RR0B + Lc Atop.
Lemma KA_split : exists K0 t, KA = K0 ++ [S t].
Proof.
  exists (map N.to_nat (removelast KA_N)), (N.to_nat 516174179%N). unfold KA.
  assert (E : KA_N = removelast KA_N ++ [516174180%N]) by (vm_compute; reflexivity).
  rewrite E at 1. rewrite map_app. cbn [map]. rewrite <- N2Nat.inj_succ. reflexivity.
Qed.
Theorem Frame_Aarr r : Frame (Aarr r) wA r.
Proof.
  unfold Aarr. rewrite lm_out_denF. cbn [lin3b2_rle.den]. rewrite !lin3d20_drift.den_flat.
  rewrite <- !Str_app_assoc, <- !app_assoc. change 0inf with (ls 0inf []).
  replace wA with (Lc [] + N.to_nat 156 + 4 + length (flat XP) + length (tc t1 ++ lin3d20_drift.flatR RR0A ++ lin3d20_drift.flatR RRtr)).
  - apply (Frame_cfgR [] (N.to_nat 156) XP (tc t1 ++ lin3d20_drift.flatR RR0A ++ lin3d20_drift.flatR RRtr) r). right. split; [reflexivity | cbn; nlia].
  - rewrite !length_app, !len_flatR. unfold wA. cbn [Lc tc length]. nlia.
Qed.
Theorem Frame_XA r : Frame (XAcfg r) wX r.
Proof.
  unfold XAcfg. rewrite <- !Str_app_assoc.
  replace wX with (Lc KA + N.to_nat nA + 4 + length (flat XA) + length (tc tE ++ [0]^^6)).
  - apply (Frame_cfgR KA (N.to_nat nA) XA (tc tE ++ [0]^^6) r). left. exact KA_split.
  - rewrite length_app, len_lpow. unfold wX. cbn. nlia.
Qed.
Theorem Frame_WS_KA Atop os : Frame (WS (Atop ++ KA) os) (wW Atop) (objR os).
Proof.
  unfold wW. apply Frame_WS. destruct KA_split as (K0 & t & E). exists (Atop ++ K0), t.
  rewrite E, app_assoc. reflexivity.
Qed.
Theorem Frame_Barr Atop os : Forall (le 2) Atop -> Frame (Barr Atop os) (wB Atop) (objR os).
Proof.
  intro HA. unfold Barr. rewrite lm_out_denF. cbn [lin3b2_rle.den]. rewrite lin3d20_drift.den_flat, rs_flat.
  rewrite <- !Str_app_assoc, <- !app_assoc. change 0inf with (ls 0inf []).
  replace (wB Atop) with (Lc [] + N.to_nat 156 + 4 + length (flat XP) +
                          length (tc t1 ++ lin3d20_drift.flatR RR0B ++ flat (tl0 (fwp Atop)))).
  - apply (Frame_cfgR [] (N.to_nat 156) XP (tc t1 ++ lin3d20_drift.flatR RR0B ++ flat (tl0 (fwp Atop))) (objR os)). right. split; [reflexivity | cbn; nlia].
  - rewrite !length_app, len_flatR, cells_tl0_fwp by exact HA. unfold wB. cbn [Lc tc length]. nlia.
Qed.
Lemma flat_XA_len : length (flat XA) = 223.  Proof. vm_compute. reflexivity. Qed.
Lemma rl_B : (rl RR0A + rl RRtr = rl RR0B + N.to_nat 484302324 + 48)%nat.
Proof.
  unfold rl. pose proof lin3d20_drift.rlen_B as H.
  assert (E : lin3d20_drift.rlenN (RR0A ++ RRtr) = (lin3d20_drift.rlenN RR0A + lin3d20_drift.rlenN RRtr)%N).
  { vm_compute. reflexivity. }
  rewrite E in H. nlia.
Qed.
Lemma Frame_shift c w (z : list Sym) r : Frame c w (z *> r) -> Frame c (w + length z) r.
Proof.
  intros (q & W & h & R & E & H1 & H2 & H3). exists q, W, h, (R ++ z). rewrite Str_app_assoc.
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. rewrite length_app. nlia.
Qed.
Theorem Frame_Aarr10 r : Frame (Aarr ([0]^^10 *> r)) (wA + 10) r.
Proof. change 10 with (length ([0]^^10 : list Sym)) at 2. apply Frame_shift, Frame_Aarr. Qed.
Theorem A_half_width Atop : (Z.of_nat (wA + 10) - Z.of_nat wX + Z.of_nat (wW Atop) - Z.of_nat (wB Atop) = -48)%Z.
Proof.
  unfold wA, wX, wW, wB. rewrite Lc_app, flat_XA_len. pose proof rl_B.
  assert (EA : Z.of_nat (N.to_nat nA) = 484302200%Z) by (rewrite N_nat_Z; reflexivity). nlia.
Qed.
Theorem leftend_A_half :
  (forall r, Aarr ([0]^^10 *> r) -[tm]->+ XAcfg r) /\
  (forall Atop os, Forall (le 2) Atop -> WS (Atop ++ KA) os -[tm]->+ Barr Atop os) /\
  (forall r, Frame (Aarr ([0]^^10 *> r)) (wA + 10) r) /\ (forall r, Frame (XAcfg r) wX r) /\
  (forall Atop os, Frame (WS (Atop ++ KA) os) (wW Atop) (objR os)) /\
  (forall Atop os, Forall (le 2) Atop -> Frame (Barr Atop os) (wB Atop) (objR os)) /\
  (forall Atop, (Z.of_nat (wA + 10) - Z.of_nat wX + Z.of_nat (wW Atop) - Z.of_nat (wB Atop) = -48)%Z).
Proof.
  split; [intro r; exact (cycA_full r)|].
  split; [intros Atop os HA; exact (arrive_KA Atop os HA)|].
  split; [exact Frame_Aarr10|]. split; [exact Frame_XA|]. split; [exact Frame_WS_KA|].
  split; [exact Frame_Barr|]. exact A_half_width.
Qed.
End lin3d24_leftend.

Module lin3d1_left.
Lemma to_nat_add_small (a : N) (d : nat) : N.to_nat (a + N.of_nat d) = N.to_nat a + d.
Proof. rewrite N2Nat.inj_add, Nat2N.id. reflexivity. Qed.
End lin3d1_left.

Module lin3d1_level2.
Import Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3t_lang lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_walk lin3c7_ovf lin3d1_sim6
 lin3d1_cycle lin3d1_left List Arith Lia NArith PArith Bool ListNotations.
Definition q_eqb (a b : Q) : bool :=
  match a, b with A, A | B, B | C, C | D, D | E, E | F, F => true | _, _ => false end.
Lemma q_eqb_eq a b : q_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; congruence. Qed.
Definition cfg_neqb (c c' : rcfg) : bool :=
  let '(q, LL, s, RR) := c in let '(q', LL', s', RR') := c' in
  q_eqb q q' && sym_eqb s s' && run_eqb (napp LL []) (napp LL' []) && run_eqb (napp RR []) (napp RR' []).
Lemma cfg_neqb_den c c' r : cfg_neqb c c' = true -> denoteF c r = denoteF c' r.
Proof.
  destruct c as [[[q LL] s] RR], c' as [[[q' LL'] s'] RR']. cbn [cfg_neqb]. intro H.
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply q_eqb_eq in H1. apply sym_eqb_true in H2. subst.
  rewrite !denoteF_eq, (norm_den LL LL' 0inf H3), (norm_den RR RR' r H4). reflexivity.
Qed.
Definition VD : list rt := concat (repeat [T1; T0] 26) ++ [T1; T1; T1; T1; T0; T0; T0].
Definition bstar : N := 732585528702988010%N.
Definition Wstar : N := 732585528218685800%N.
Definition gD : N := 732585528218685682%N.
Definition BarrD : rcfg := lm_out [] 156 XP t1 (RR0B ++ [(S0, bstar)] ++ rle_cells ([1;1;1;1;1;1;1] ++ flat VD)).
Lemma phaseA_check : cfg_neqb (fst (sim6 2234 (EAout Wstar))) BarrD = true /\ (1 <=? snd (sim6 2234 (EAout Wstar)))%N = true.
Proof. split; vm_compute; reflexivity. Qed.
Theorem phaseA r : denoteF (EAout Wstar) r -[tm]->+ denoteF BarrD r.
Proof.
  destruct phaseA_check as [H1 H2]. destruct (sim6 2234 (EAout Wstar)) as [c' n] eqn:E. cbn [fst snd] in *.
  apply N.leb_le in H2. rewrite <- (cfg_neqb_den c' BarrD r H1). exact (sim6_plus _ _ _ _ E H2 r).
Qed.
Lemma XA_eq r : denoteF (EAout Wstar) r = cfgR (ls 0inf (map N.to_nat KA_N)) (N.to_nat nA) XA (tc tE *> [0]^^(N.to_nat Wstar) *> r).
Proof.
  unfold EAout. rewrite lm_out_denF. cbn [den].
  rewrite <- (app_nil_r (stack_runsN KA_N)), stack_runsN_den. reflexivity.
Qed.
Lemma den_single (n : N) x : den [(S0, n)] x = [0]^^(N.to_nat n) *> x.
Proof. reflexivity. Qed.
Lemma Eb : N.to_nat bstar = N.to_nat 484302324 + (N.to_nat gD + 4).
Proof. rewrite <- (to_nat_add_small gD 4), <- N2Nat.inj_add. reflexivity. Qed.
Lemma BarrD_eq r : denoteF BarrD r =
  denoteF (lm_out [] 156 XP t1 RR0B) ([0]^^(N.to_nat 484302324) *> [0]^^(N.to_nat gD + 4) *> ([1;1;1;1;1;1;1] ++ flat VD) *> r).
Proof.
  unfold BarrD. rewrite !lm_out_denF. rewrite den_app.
  rewrite den_app, den_single, rle_cells_den, Eb, zeros_split. reflexivity.
Qed.
End lin3d1_level2.

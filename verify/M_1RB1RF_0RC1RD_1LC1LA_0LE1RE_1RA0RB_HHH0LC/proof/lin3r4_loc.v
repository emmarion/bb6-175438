From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r3_win.
Import lin3r_rules lin3b2_rle lin3b2_walk lin3e1b_sim9 lin3s4_sim lin3r3_win.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition NRW : nat := 16.
Definition BW : N := 64.
Definition ZL : nat := 64.
Definition LFUEL : nat := 20000.
Lemma repeat_lpow_sym (b : Sym) k : repeat b k = [b]^^k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat lpow]. rewrite IH. reflexivity. Qed.
Fixpoint takeW (nr : nat) (LL : list run) : list Sym * list run :=
  match LL with
  | [] => (repeat S0 ZL, [])
  | (b, n) :: L' =>
    let peek := if (3 <=? n)%N then ([b; b], (b, (n - 2)%N) :: L') else ([], LL) in
    match nr with
    | O => peek
    | S nr' => if (n <=? BW)%N then let '(cs, rest) := takeW nr' L' in (repeat b (N.to_nat n) ++ cs, rest)
               else peek
    end
  end.
Lemma takeW_den nr : forall LL cs rest, takeW nr LL = (cs, rest) -> den LL 0inf = cs *> den rest 0inf.
Proof.
  induction nr as [|nr IH]; intros LL cs rest H.
  - destruct LL as [|[b n] L']; cbn [takeW] in H.
    + injection H as <- <-. symmetry. exact (zeros_inf ZL).
    + destruct (N.leb_spec 3 n) as [Hn|Hn]; injection H as <- <-; [|reflexivity].
      cbn [den]. replace (N.to_nat n) with (2 + N.to_nat (n - 2)) by lia.
      rewrite lpow_add, Str_app_assoc. reflexivity.
  - destruct LL as [|[b n] L']; cbn [takeW] in H.
    + injection H as <- <-. symmetry. exact (zeros_inf ZL).
    + destruct (N.leb_spec n BW) as [Hb|Hb].
      * destruct (takeW nr L') as [cs0 rest0] eqn:E. injection H as <- <-.
        cbn [den]. rewrite (IH _ _ _ E), repeat_lpow_sym, <- Str_app_assoc. reflexivity.
      * destruct (N.leb_spec 3 n) as [Hn|Hn]; injection H as <- <-; [|reflexivity].
        cbn [den]. replace (N.to_nat n) with (2 + N.to_nat (n - 2)) by lia.
        rewrite lpow_add, Str_app_assoc. reflexivity.
Qed.
Definition pushL (cs : list Sym) (L : list run) : list run := fold_right (fun b acc => pushn b 1 acc) L cs.
Lemma pushL_den cs L : den (pushL cs L) 0inf = cs *> den L 0inf.
Proof.
  induction cs as [|b cs IH]; [reflexivity|]. cbn [pushL fold_right].
  rewrite pushn_den. fold (pushL cs L). rewrite IH. reflexivity.
Qed.
Definition lstop (c : wcfg) : bool :=
  match c with (C, S0 :: _, S1, S0 :: _) => true | _ => false end.
Definition lcand (c : wcfg) : bool :=
  match c with (B, _, S0, S1 :: _) => true | _ => false end.
Fixpoint lsearch (fuel : nat) (c : wcfg) (i : nat) (best : option nat) : option nat :=
  match fuel with
  | O => best
  | S f => match wstep c with
           | Some c' => if lstop c' then Some (S i) else lsearch f c' (S i) (if lcand c' then Some (S i) else best)
           | None => best
           end
  end.
Fixpoint wsteps (n : nat) (c : wcfg) : option wcfg :=
  match n with
  | O => Some c
  | S n' => match wstep c with Some c' => wsteps n' c' | None => None end
  end.
Lemma wsteps_sound l r n : forall c c', wsteps n c = Some c' -> wden l r c -[tm]->> n / wden l r c'.
Proof.
  induction n as [|n IH]; intros c c' H; cbn [wsteps] in H.
  - injection H as <-. apply multistep_0.
  - destruct (wstep c) as [c1|] eqn:Hs; [|discriminate].
    eapply multistep_S; [apply (wstep_sound l r _ _ Hs)|exact (IH _ _ H)].
Qed.
Definition chshape (c : rcfg) : bool :=
  match c with (C, (S0, _) :: _, S1, (S0, _) :: _) => true | _ => false end.
Definition try_loc (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  if chshape c && (match at_lm9 c with Some _ => true | None => match walk_move c with Some _ => true | None => false end end)
  then None else
  let '(lw, Lr) := takeW NRW LL in
  let '(rw, Rr) := takeW NRW RR in
  match lsearch LFUEL (q, lw, s, rw) 0 None with
  | Some (S n) =>
    match wsteps (S n) (q, lw, s, rw) with
    | Some (q', lw', s', rw') => Some ((q', pushL lw' Lr, s', pushL rw' Rr), N.of_nat (S n))
    | None => None
    end
  | _ => None
  end.
Theorem try_loc_sound : MSound try_loc.
Proof.
  intros c c' k H. destruct c as [[[q LL] s] RR]. unfold try_loc in H.
  match type of H with (if ?b then _ else _) = _ => destruct b; [discriminate|] end.
  destruct (takeW NRW LL) as [lw Lr] eqn:EL. destruct (takeW NRW RR) as [rw Rr] eqn:ER.
  destruct (lsearch LFUEL (q, lw, s, rw) 0 None) as [[|n]|]; try discriminate.
  destruct (wsteps (S n) (q, lw, s, rw)) as [[[[q' lw'] s'] rw']|] eqn:Ew; [|discriminate].
  injection H as <- <-.
  pose proof (wsteps_sound (den Lr 0inf) (den Rr 0inf) _ _ _ Ew) as Hm.
  exists (S n). split; [lia|].
  rewrite !denote_eq, !pushL_den, (takeW_den _ _ _ _ EL), (takeW_den _ _ _ _ ER). exact Hm.
Qed.

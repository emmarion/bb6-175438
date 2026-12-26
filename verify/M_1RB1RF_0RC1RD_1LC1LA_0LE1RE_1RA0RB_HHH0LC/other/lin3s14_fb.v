From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3b2_sim lin3b2_shift lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition hasNZ (LL : list run) : bool := existsb (fun r => negb (N.eqb (snd r) 0)) LL.
Lemma pop_app LL X : hasNZ LL = true -> pop (LL ++ X) = (fst (pop LL), snd (pop LL) ++ X).
Proof.
  induction LL as [|[b n] L' IH]; intro H; [discriminate|].
  cbn [hasNZ existsb snd] in H. destruct n as [|p].
  - cbn [app pop]. apply IH. exact H.
  - destruct p; reflexivity.
Qed.
Lemma pop_hasNZ LL : hasNZ (snd (pop LL)) = true -> hasNZ LL = true.
Proof.
  induction LL as [|[b n] L' IH]; intro H; [exact H|]. destruct n as [|p].
  - cbn [pop] in H. cbn [hasNZ existsb snd negb N.eqb orb]. exact (IH H).
  - unfold hasNZ. cbn [existsb snd]. reflexivity.
Qed.
Lemma takeP_hasNZ P : forall LL, hasNZ (snd (takeP P LL)) = true -> hasNZ LL = true.
Proof.
  induction P as [|P IH]; intros LL H; [exact H|]. cbn [takeP] in H.
  destruct (pop LL) as [h LL'] eqn:E. destruct (takeP P LL') as [c LL''] eqn:E2. cbn [snd] in H.
  apply pop_hasNZ. rewrite E. cbn [snd]. apply IH. rewrite E2. exact H.
Qed.
Lemma takeP_app P : forall LL X, hasNZ (snd (takeP P LL)) = true ->
  takeP P (LL ++ X) = (fst (takeP P LL), snd (takeP P LL) ++ X).
Proof.
  induction P as [|P IH]; intros LL X H; [reflexivity|]. cbn [takeP] in *.
  pose proof (takeP_hasNZ (S P) LL) as HL. cbn [takeP] in HL.
  destruct (pop LL) as [h LL'] eqn:E. destruct (takeP P LL') as [c LL''] eqn:E2. cbn [snd fst] in *.
  rewrite (pop_app LL X (HL H)), E. cbn [fst snd].
  assert (H2 : hasNZ (snd (takeP P LL')) = true) by (rewrite E2; exact H).
  rewrite (IH LL' X H2), E2. reflexivity.
Qed.
Lemma hasNZ_ne LL : hasNZ LL = true -> LL <> [].
Proof. destruct LL; [discriminate|congruence]. Qed.
Lemma step1_appL q LL s RR X c' : hasNZ LL = true -> step1 (q, LL, s, RR) = Some c' ->
  step1 (q, LL ++ X, s, RR) = Some (appL c' X).
Proof.
  intros H E. unfold step1 in *. destruct (tm (q, s)) as [[[s' []] q']|]; [| |discriminate];
    injection E as <-; cbn [appL].
  - rewrite (pop_app LL X H). reflexivity.
  - rewrite (pushn_app s' 1 LL X (hasNZ_ne _ H)). reflexivity.
Qed.
Lemma macro_appL q LL s RR X c' k : hasNZ LL = true -> macro (q, LL, s, RR) = Some (c', k) ->
  macro (q, LL ++ X, s, RR) = Some (appL c' X, k).
Proof.
  intros HNZ H. assert (HS : forall c1, step1 (q, LL, s, RR) = Some c1 -> step1 (q, LL ++ X, s, RR) = Some (appL c1 X)) by (intros c1; apply step1_appL; exact HNZ).
  destruct LL as [|[b n] L']; [discriminate|]. cbn [app] in *. unfold macro in *.
  destruct q, b, n as [|p], s;
    try (match type of H with context [step1 ?c0] => revert H; destruct (step1 c0) as [c1|] eqn:E; intro H end;
         [injection H as <- <-; rewrite (HS _ eq_refl); reflexivity|discriminate]);
    injection H as <- <-; reflexivity.
Qed.
Lemma shift_appL q LL s RR X c' k : hasNZ (snd (takeP Pwin LL)) = true -> shift (q, LL, s, RR) = Some (c', k) ->
  shift (q, LL ++ X, s, RR) = Some (appL c' X, k).
Proof.
  intros HT H. unfold shift in *. rewrite (takeP_app Pwin LL X HT).
  destruct (takeP Pwin LL) as [p L'] eqn:ET. cbn [fst snd].
  repeat match type of H with context [match ?x with _ => _ end] => destruct x; try discriminate end;
    try (injection H as <- <-; cbn [appL]; rewrite app_assoc; reflexivity).
Qed.
Definition m9fb0 (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  if hasNZ LL then
    if is_wc c then macro c else
    match (if hasNZ (snd (takeP Pwin LL)) then shift c else None) with
    | Some r => Some r
    | None => macro c
    end
  else None.
Theorem m9fb0_sound c c' k X : m9fb0 c = Some (c', k) -> LB (denote (appL c X)) (denote (appL c' X)) k.
Proof.
  destruct c as [[[q LL] s] RR]. unfold m9fb0. destruct (hasNZ LL) eqn:HN; [|discriminate].
  assert (HM : macro (q, LL, s, RR) = Some (c', k) -> LB (denote (appL (q, LL, s, RR) X)) (denote (appL c' X)) k).
  { intro E. exists (N.to_nat k). split; [lia|]. apply macro_sound. cbn [appL]. exact (macro_appL _ _ _ _ X _ _ HN E). }
  destruct (is_wc (q, LL, s, RR)); [exact HM|].
  destruct (hasNZ (snd (takeP Pwin LL))) eqn:HT; [|exact HM].
  destruct (shift (q, LL, s, RR)) as [[c1 k1]|] eqn:E; [|exact HM].
  intro H. injection H as <- <-. exists (N.to_nat k1). split; [lia|]. apply shift_sound. cbn [appL].
  exact (shift_appL _ _ _ _ X _ _ HT E).
Qed.
Definition m9fbL (sc : lscfg) : option (lscfg * N) :=
  match sc with
  | ((c, []), ZL) => match m9fb0 c with Some (c', k) => Some (((c', []), ZL), k) | None => None end
  | _ => None
  end.
Theorem m9fbL_sound : LSound m9fbL.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. destruct Z as [|z Z]; [|discriminate]. cbn [m9fbL].
  destruct (m9fb0 c) as [[c1 k1]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <- <-.
  cbn [sdenL]. rewrite !sden_nil. exact (m9fb0_sound _ _ _ _ E).
Qed.

From BusyCoq Require BB62 TM.
From L3 Require lin3e3_memo.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3b2_sim lin3s11_tape lin3e4_loc lin3e4_memo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Section Gen.
Variable stp : rcfg -> option (rcfg * N).
Hypothesis Hstp : WLoc stp.
Fixpoint wrunG (n : nat) (c : rcfg) : option rcfg :=
  match n with
  | O => Some c
  | S n' => match stp c with Some (c', _) => wrunG n' c' | None => None end
  end.
Lemma wrunG_sound n : forall c c', wrunG n c = Some c' ->
  forall X, denote (appR c X) -[tm]->* denote (appR c' X).
Proof using Hstp.
  induction n as [|n IH]; intros c c' H X; cbn [wrunG] in H.
  - injection H as <-. apply evstep_refl.
  - destruct (stp c) as [[c1 k1]|] eqn:E; [|discriminate].
    destruct (Hstp c c1 k1 E X) as (t & _ & Ht).
    eapply evstep_trans; [apply multistep_evstep_iff; exists t; exact Ht | exact (IH _ _ H X)].
Qed.
Definition winG (n nz : nat) (g : N) (q : Q) (LL : list run) (s : Sym) (W : list run)
  (q' : Q) (L' : list run) (s' : Sym) (W' : list run) (g' : N) : bool :=
  match wrunG n (q, LL, s, W ++ (S0, g) :: repeat (S0, 0%N) nz) with
  | Some (q1, L1, s1, R1) =>
    match splitGap R1 with
    | Some (W1, g1) => lin3e3_memo.q_eqb q1 q' && lin3e3_memo.runs_eqb L1 L' && sym_eqb s1 s' &&
                       lin3e3_memo.runs_eqb W1 W' && N.eqb g1 g'
    | None => false
    end
  | None => false
  end.
Theorem win_runG n nz g q LL s W q' L' s' W' g' : winG n nz g q LL s W q' L' s' W' g' = true ->
  forall G X, (g <= G)%N ->
  denote (q, LL, s, W ++ (S0, G) :: X) -[tm]->* denote (q', L', s', W' ++ (S0, (g' + (G - g))%N) :: X).
Proof using Hstp.
  unfold winG. destruct (wrunG n _) as [[[[q1 L1] s1] R1]|] eqn:Ew; [|discriminate].
  destruct (splitGap R1) as [[W1 g1]|] eqn:Es; [|discriminate].
  intro H. repeat (apply andb_prop in H as [H ?]).
  apply lin3e3_memo.q_eqb_true in H. apply N.eqb_eq in H0.
  repeat match goal with
  | Hx : lin3e3_memo.runs_eqb _ _ = true |- _ => apply lin3e3_memo.runs_eqb_true in Hx
  | Hx : sym_eqb _ _ = true |- _ => apply sym_eqb_true in Hx
  end.
  subst q1 L1 s1 W1 g1.
  assert (HM : forall X, (q, (den LL 0inf, s, den (W ++ (S0, g) :: X) 0inf)) -[tm]->*
                         (q', (den L' 0inf, s', den (W' ++ (S0, g') :: X) 0inf))).
  { intro X. pose proof (wrunG_sound _ _ _ Ew X) as HL.
    cbn [appR] in HL. rewrite !denote_eq in HL.
    rewrite (splitGap_spec _ _ _ Es X) in HL.
    rewrite <- app_assoc, den_app in HL. cbn [app den] in HL. rewrite den_zeros in HL.
    rewrite den_app. cbn [den]. exact HL. }
  intros G X HG. specialize (HM ((S0, (G - g)%N) :: X)).
  rewrite !lin3e3_memo.den_split in HM.
  replace (g + (G - g))%N with G in HM by lia.
  rewrite !denote_eq. exact HM.
Qed.
End Gen.

From BusyCoq Require BB62.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3s11_tape lin3s11_frame lin3s12_sweep lin3s4_sweep3 lin3s14_rmac2.
From Coq Require Import List Arith Lia NArith.
Import ListNotations.
Lemma swp3S_unf a g R' : swp3S ((S1, a) :: (S0, g) :: R') =
  if (N.ltb 0 a && N.eqb (N.modulo a 3) 0)%bool then
    let m := N.to_nat (a / 3 - 1) in
    if N.eqb g 1 then
      match R' with
      | (S1, _) :: _ => match swp3S R' with
                        | Some (ms, g2, R2) => Some (m :: ms, g2, R2)
                        | None => Some ([m], g, R') end
      | _ => Some ([m], g, R')
      end
    else if N.ltb 1 g then Some ([m], g, R') else None
  else None.
Proof. reflexivity. Qed.
Lemma swp3S_none_app h r2 R2 X : swp3S ((S1, h) :: r2 :: R2) = None -> swp3S (((S1, h) :: r2 :: R2) ++ X) = None.
Proof.
  destruct r2 as [[] g3]; [|intros _; reflexivity]. intro E. cbn [app]. rewrite swp3S_unf in E |- *.
  destruct (_ && _)%bool; [|reflexivity]. cbv zeta in E |- *.
  destruct (N.eqb g3 1); [|destruct (N.ltb 1 g3); [discriminate|reflexivity]].
  destruct R2 as [|[[] x] R3]; [exfalso; revert E; cbv iota; congruence|exfalso; revert E; cbv iota; congruence|].
  exfalso. revert E. destruct (swp3S ((S1, x) :: R3)) as [[[? ?] ?]|]; congruence.
Qed.
Lemma swp3S_app_n n : forall R ms g R' X, (length R <= n)%nat -> swp3S R = Some (ms, g, R') -> rlen 2 R' = true ->
  swp3S (R ++ X) = Some (ms, g, R' ++ X).
Proof.
  induction n as [|n IHn]; intros R ms g R' X Hn H HL; [destruct R; [discriminate|cbn in Hn; lia]|].
  destruct R as [|[[] a] [|[[] g0] R1]]; try discriminate.
  cbn [app]. rewrite swp3S_unf in H |- *.
  destruct (N.ltb 0 a && N.eqb (N.modulo a 3) 0)%bool; [|discriminate]. cbv zeta in H |- *.
  destruct (N.eqb g0 1).
  - destruct R1 as [|[[] h] R2].
    + injection H as <- <- <-. discriminate.
    + injection H as <- <- <-. reflexivity.
    + change ((S1, h) :: R2 ++ X) with (((S1, h) :: R2) ++ X).
      match type of H with context [swp3S ?t] => revert H; destruct (swp3S t) as [[[ms2 g2] R3]|] eqn:E; intro H end.
      * injection H as <- <- <-. cbn in Hn. rewrite (IHn _ ms2 g2 R3 X); [reflexivity| |exact E|exact HL]; cbn in *; lia.
      * injection H as <- <- <-. destruct R2 as [|r2 R2]; [discriminate|].
        pose proof (swp3S_none_app h r2 R2 X E) as E2.
        match goal with |- context [swp3S ?t] => replace (swp3S t) with (@None (list nat * N * list run)) by (symmetry; exact E2) end.
        reflexivity.
  - destruct (N.ltb 1 g0); [|discriminate]. injection H as <- <- <-. reflexivity.
Qed.
Lemma swp3S_app R ms g R' X : swp3S R = Some (ms, g, R') -> rlen 2 R' = true -> swp3S (R ++ X) = Some (ms, g, R' ++ X).
Proof. apply (swp3S_app_n (length R)). lia. Qed.
Definition sweepR (sc : scfg) : option (scfg * N) :=
  match sc with
  | ((B, LL, S0, RR), Z) =>
    match swp3S RR with
    | Some (ms, g, R') => if rlen 2 R' then Some (((B, pushOuts ms LL, S0, pushn S0 (g - 1) R'), Z), N.of_nat (cnt ms))
                          else None
    | None => None
    end
  | _ => None
  end.
Theorem sweepR_sound : SMSound sweepR.
Proof.
  intros [[[[q LL] s] RR] Z] [c' Z'] k. destruct q, s; try discriminate. cbn [sweepR].
  destruct (swp3S RR) as [[[ms g] R']|] eqn:E; [|discriminate].
  destruct (rlen 2 R') eqn:HL; [|discriminate]. intro H. injection H as <- <- <-.
  assert (HF : try_sweep3F (B, LL, S0, RR ++ matI Z) = Some ((B, pushOuts ms LL, S0, pushn S0 (g - 1) R' ++ matI Z), N.of_nat (cnt ms))).
  { cbn [try_sweep3F]. rewrite (swp3S_app RR ms g R' (matI Z) E HL).
    destruct (rlen2 R' HL) as (r1 & r2 & R2 & ->). rewrite (pushn_app S0 (g - 1) (r1 :: r2 :: R2) (matI Z)) by discriminate.
    reflexivity. }
  rewrite try_sweep3F_eq in HF. exact (lin3s4_sweep3.try_sweep3_sound _ _ _ HF).
Qed.

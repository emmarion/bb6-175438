From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_episodes lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3b2_sim lin3d1_cycle lin3d24_leftend lin3d38_level0 lin3s2_level0.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Fixpoint stackN (Tk : list N) : list run :=
  match Tk with [] => [] | t :: Tk' => (S0, 1%N) :: (S1, t) :: stackN Tk' end.
Lemma stackN_den Tk L r : den (stackN Tk ++ L) r = ls (den L r) (map N.to_nat Tk).
Proof.
  induction Tk as [|t Tk IH]; [reflexivity|]. cbn [stackN app den map ls]. rewrite IH. reflexivity.
Qed.
Definition KAR : list run := stackN KA_N.
Lemma KAR_den r : den KAR r = ls r KA.
Proof. unfold KAR. pose proof (stackN_den KA_N [] r) as H. rewrite app_nil_r in H. exact H. Qed.
Fixpoint parseTop (fuel : nat) (LL : list run) : option (list N) :=
  if runs_eqb LL KAR then Some [] else
  match fuel with
  | O => None
  | S f =>
    match LL with
    | (S0, o) :: (S1, t) :: L' =>
      if (N.eqb o 1 && N.leb 2 t)%bool then
        match parseTop f L' with Some Tk => Some (t :: Tk) | None => None end
      else None
    | _ => None
    end
  end.
Lemma parseTop_spec fuel : forall LL Tk, parseTop fuel LL = Some Tk ->
  LL = stackN Tk ++ KAR /\ Forall (le 2) (map N.to_nat Tk).
Proof.
  induction fuel as [|f IH]; intros LL Tk H; cbn [parseTop] in H.
  - destruct (runs_eqb LL KAR) eqn:E; [|discriminate]. injection H as <-.
    apply runs_eqb_eq in E. subst. split; [reflexivity|constructor].
  - destruct (runs_eqb LL KAR) eqn:E.
    + injection H as <-. apply runs_eqb_eq in E. subst. split; [reflexivity|constructor].
    + destruct LL as [|[[] o] [|[[] t] L']]; try discriminate.
      destruct (N.eqb o 1 && N.leb 2 t)%bool eqn:E2; [|discriminate].
      apply andb_prop in E2 as [E2 E3]. apply N.eqb_eq in E2. apply N.leb_le in E3. subst o.
      destruct (parseTop f L') as [Tk'|] eqn:E4; [|discriminate]. injection H as <-.
      destruct (IH _ _ E4) as [-> HF]. split; [reflexivity|]. cbn [map]. constructor; [lia|exact HF].
Qed.
Fixpoint retV (Tk : list N) (V : list run) : list run :=
  match Tk with
  | [] => V
  | t :: Tk' => retV Tk' (pushm S0 (t - 2) (pushm S1 3 V))
  end.
Lemma rs_tl0_wstep (t : nat) W r : 2 <= t -> lin3w_wipe.startsPO' W = true ->
  rs (tl0 (wstep t W)) r = [0]^^(t - 2) *> [1;1;1] *> rs (tl0 W) r.
Proof.
  intros Ht HW. unfold wstep. destruct (t - 2) as [|m] eqn:Em.
  - cbn [repeat app tl0 rs rc lpow Str_app]. reflexivity.
  - cbn [repeat app tl0]. rewrite rs_repP. cbn [rs rc].
    change ([0; 1; 1; 1] *> rs (tl0 W) r) with ([0]^^1 *> [1; 1; 1] *> rs (tl0 W) r).
    rewrite app_lpow_add. rewrite Nat.add_1_r. reflexivity.
Qed.
Lemma retV_den Tk : forall W V r, Forall (le 2) (map N.to_nat Tk) -> lin3w_wipe.startsPO' W = true ->
  rs (tl0 W) r = den V 0inf ->
  rs (tl0 (lin3w_episodes.fw (map N.to_nat Tk) W)) r = den (retV Tk V) 0inf.
Proof.
  induction Tk as [|t Tk IH]; intros W V r HF HW HV; [exact HV|].
  inversion HF as [|x y Ht HF']; subst.
  cbn [map retV]. change (lin3w_episodes.fw (N.to_nat t :: map N.to_nat Tk) W)
    with (lin3w_episodes.fw (map N.to_nat Tk) (wstep (N.to_nat t) W)).
  apply IH; [exact HF'| |].
  - unfold wstep. destruct (N.to_nat t - 2); reflexivity.
  - rewrite rs_tl0_wstep by assumption. rewrite !pushm_den, HV.
    replace (N.to_nat (t - 2)) with (N.to_nat t - 2) by lia. reflexivity.
Qed.
Lemma ls_app3 l (K1 K2 : list nat) : ls l (K1 ++ K2) = ls (ls l K2) K1.
Proof. induction K1 as [|t K1 IH]; [reflexivity|]. cbn [app ls]. rewrite IH. reflexivity. Qed.
Lemma ret_run Tk a Rr : Forall (le 2) (map N.to_nat Tk) -> (2 <= a)%N ->
  denote (C, stackN Tk ++ KAR, S1, (S0, a) :: Rr) -[tm]->+
  denote (C, LL0, S1, preB ++ retV Tk (pushm S0 (a - 2) Rr)).
Proof.
  intros HF Ha.
  set (r := den (pushm S0 (a - 2) Rr) 0inf).
  pose proof (leftend_ret_frame (map N.to_nat Tk) [Tp] r HF eq_refl) as H.
  assert (E1 : denote (C, stackN Tk ++ KAR, S1, (S0, a) :: Rr) =
               lin3w_wipe.CHr 0inf (map N.to_nat Tk ++ KA) [Tp] r).
  { rewrite denote_eq, stackN_den, KAR_den. unfold lin3w_wipe.CHr. rewrite ls_app3.
    unfold r. rewrite pushm_den. cbn [den rs rc].
    replace (N.to_nat a) with (2 + N.to_nat (a - 2)) by lia. rewrite <- app_lpow_add.
    reflexivity. }
  rewrite E1. eapply progress_evstep_trans; [exact H|].
  rewrite Barr0_eq, denote_eq.
  pose proof den_preB as HPB. revert HPB.
  generalize preB (pre0 ++ RR0B) (den LL0 0inf). intros PB P0 L0 HPB.
  rewrite den_app, HPB.
  rewrite (retV_den Tk [Tp] (pushm S0 (a - 2) Rr) r HF eq_refl) by (cbn [tl0 rs]; reflexivity).
  apply evstep_refl.
Qed.

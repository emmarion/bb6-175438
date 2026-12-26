From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d28_dd lin3d32_climb.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3d25_train lin3b2_rle lin3e0_sim lin3s11_tape lin3s13_ms48.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Fixpoint simN (lim : N) (n : nat) (sc : scfg) : option scfg :=
  match n with
  | O => Some sc
  | S n' => match moveSLA lim sc with Some (_, (sc', _)) => simN lim n' sc' | None => None end
  end.
Lemma simN_sound lim n : forall sc sc', simN lim n sc = Some sc' -> sden sc -[tm]->* sden sc'.
Proof.
  induction n as [|n IH]; intros sc sc' H; cbn [simN] in H.
  - injection H as <-. apply evstep_refl.
  - destruct (moveSLA lim sc) as [[j [sc1 k]]|] eqn:E; [|discriminate].
    destruct (moveSLA_sound _ _ _ _ _ E) as (t & _ & Ht).
    eapply evstep_trans; [apply multistep_evstep_iff; exists t; exact Ht | exact (IH _ _ H)].
Qed.
Definition simB (lim : N) (n : nat) (c c' : rcfg) : bool :=
  match simN lim n (c, []) with
  | Some (c1, []) => rcfg_eqb c1 c'
  | _ => false
  end.
Theorem sim_run lim n c c' : simB lim n c c' = true -> denote c -[tm]->* denote c'.
Proof.
  unfold simB. destruct (simN lim n (c, [])) as [[c1 [|z Z]]|] eqn:E; try discriminate.
  intro H. apply rcfg_eqb_eq in H. subst c1.
  pose proof (simN_sound _ _ _ _ E) as R. cbn [sden matI appR] in R.
  destruct c as [[[q L] s] R0]. destruct c' as [[[q' L'] s'] R1]. cbn [appR] in R. rewrite !app_nil_r in R. exact R.
Qed.
Fixpoint trN (gs : list N) (Y : list run) : list run :=
  match gs with [] => Y | g :: gs' => (S1, 6%N) :: (S0, g) :: trN gs' Y end.
Lemma trN_den gs : forall Y r, den (trN gs Y) r = trainR (map N.to_nat gs) (den Y r).
Proof. induction gs as [|g gs IH]; intros Y r; [reflexivity|]. cbn [trN den map trainR]. rewrite IH. reflexivity. Qed.
Definition hcN (q : nat) : list N := map Z.to_N (lin3d32_climb.hcZ q).
Lemma hcN_eq q : map N.to_nat (hcN q) = lin3d32_climb.hc q.
Proof.
  unfold hcN. rewrite <- lin3d32_climb.hcZ_eq, !map_map.
  rewrite <- (map_id (lin3d32_climb.hc q)) at 2. apply map_ext. intro a. lia.
Qed.
Definition DdR : list run := [(S1, 12%N); (S0, 1%N); (S1, 2%N)].
Lemma DdR_den Y r : den (DdR ++ Y) r = lin3d28_dd.Dd *> den Y r.
Proof. reflexivity. Qed.

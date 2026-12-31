
(* 1 former file, as a module of its old name. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool List NArith ZArith Lia.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c3_to_d16_seeds d18_to_d26_hand e12_to_e12_place r_to_t_count lin3s7_blk.
Unset Lia Cache. Unset Nia Cache.

Module lin3z09_fd.
(* A register falls through all its levels in one gap: one level by drop_O, and the fresh register behind it by free_fall. *)
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3s3_ret lin3s10_lm lin3s7_blk lin3d25_train lin3e12_fall.
Local Open Scope N_scope.
(* The train of a register of size q with L = LpN q, written in runs *)
Fixpoint trainRuns (L : N) (q : nat) (rr : list run) : list run :=
  match q with O => rr | S q' => let L' := N.shiftr L 2 in (S1, 6) :: (S0, 6 * L') :: trainRuns L' q' rr end.
Definition endRuns (T : tailT) (rr : list run) : list run :=
  match T with tE => (S1, 6) :: (S0, 1) :: (S1, 7) :: rr | _ => (S1, 12) :: (S0, 1) :: (S1, 2) :: rr end.
Lemma trainRuns_den q rr r : den (trainRuns (LpN q) q rr) r = trainR (dts q) (den rr r).
Proof.
  induction q as [|q IH]; [reflexivity|]. cbn [trainRuns]. cbv zeta.
  replace (N.shiftr (LpN (S q)) 2) with (LpN q) by (rewrite LpN_S, N.shiftr_div_pow2; change (2 ^ 2) with 4; lia).
  cbn [den dts trainR]. rewrite IH, LpN_eq. replace (N.to_nat (6 * N.of_nat (Lp q))) with (6 * Lp q)%nat by lia. reflexivity.
Qed.
Definition fall (e : tapeEdge) (v : lmv) (Fm : fam) (s : N) : option rcfg :=
  match Fm with
  | FO (S p) T => let L := LpN p in
    match take_gap e (vR v) (3 * s + 8 * L + 4 * N.of_nat p + 21 - N.of_nat (rl (enc (vDg v)))) with
    | Some rr => Some (C, stackN [2; 6 + 3 * s + vn v] ++ vL0 v, S1, (S0, 2 + 6 * L) :: trainRuns L p (endRuns T rr))
    | None => None
    end
  | _ => None
  end.
Lemma fall_sound e v Fm s d : known v = Some (Fm, s) -> fall e v Fm s = Some d ->
  forall l r, readV v l (edgeTail e r) -[tm]->* denoteAt d l (edgeTail e r).
Proof.
  intros K J l r. destruct (known_ok _ _ _ K) as (HT & M & D & T0). destruct Fm as [[] [|p] [T|]]; try discriminate. cbn [fall maxSN famOK] in *.
  assert (Dg : vDg v = phiO (S p) (N.to_nat s)) by (rewrite D, <- (N2Nat.id s) at 1; exact (phiON_eq (S p) (N.to_nat s))).
  assert (T1 : vT v = T) by exact T0. clear T0 D.
  destruct (take_gap _ _ _) as [rr|] eqn:G; [|discriminate]. apply Some_inj in J as <-. rewrite Dg in G. pose proof (LpN_eq p) as EL. pose proof (LpN_eq (S p)) as ES.
  pose proof (clO_le (S p) (N.to_nat s)) as Cl. pose proof (lin3d18_late.Lp_ge p). pose proof (Bgap_eq p). pose proof (Bgap_Kd p). unfold clO in *.
  unfold readV, vX. rewrite (take_gap_spec _ _ _ _ r G), Dg, T1.
  eapply evstep_trans.
  { apply (drop_O T (S p) (N.to_nat s) _ _ (Bgap p) _ _ HT); [lia|lia|]. unfold clO. replace (S p - 1)%nat with p by lia. lia. }
  replace (S p - 1)%nat with p by lia.
  eapply evstep_trans; [apply progress_evstep, (free_fall T p _ (Bgap p) 0 _ HT); lia|].
  cbn [denoteAt den]. rewrite stackN_den, trainRuns_den. unfold openTrain, train.
  replace (N.to_nat (2 + 6 * LpN p)) with (2 + 6 * Lp p)%nat by lia. cbn [map]. replace (N.to_nat (6 + 3 * s + vn v)) with (6 + 3 * N.to_nat s + N.to_nat (vn v))%nat by lia.
  destruct HT as [-> | ->]; apply evstep_refl.
Qed.
(* A register falls if the gap is wide enough, and else it turns as often as the gap pays for. *)
Definition turn (e : tapeEdge) (v : lmv) : option rcfg :=
  match known v with
  | Some (Fm, s) => match fall e v Fm s with Some d => Some d | None => jump e v Fm s end
  | None => None
  end.
Lemma turn_sound e : VSound e (turn e).
Proof.
  intros v d. unfold turn. destruct (known v) as [[Fm s]|] eqn:K; [|discriminate]. destruct (fall e v Fm s) as [d1|] eqn:E.
  - intro H. apply Some_inj in H as <-. exact (fall_sound _ _ _ _ _ K E).
  - exact (jump_sound _ _ _ _ _ K).
Qed.
End lin3z09_fd.

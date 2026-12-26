From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s7_blk lin3s7_cells lin3s7_child lin3s8_chain lin3s8_absorb.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition headGap (R : list run) : N := match R with (S0, G) :: _ => G | _ => 0 end.
Fixpoint chRun (F : fam) (s : N) (f : fstate) (R : list run) (m : nat)
  : option (N * fam * N * fstate * list run * list N) :=
  match m with
  | O => Some (0, F, s, f, R, [])
  | S m' =>
    match chO F (Some f) R with
    | Some (inc, F2, s2, f2, R2) =>
      match chRun F2 s2 f2 R2 m' with
      | Some (inc', F3, s3, f3, R3, gs) => Some (inc + inc', F3, s3, f3, R3, headGap R :: gs)
      | None => None
      end
    | None => None
    end
  end.
Theorem chRun_sound m : forall F s f R inc F' s' f' R' gs l0 n, CInv F s (Some f) ->
  chRun F s f R m = Some (inc, F', s', f', R', gs) ->
  famOK F' /\ (s' <= maxSN F')%N /\ CInv F' s' (Some f') /\
  cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den R 0inf) -[tm]->*
  cfgR l0 (N.to_nat inc + n) (enc (fst (phiFN F' s'))) (tc (snd (phiFN F' s')) *> den R' 0inf).
Proof.
  induction m as [|m IH]; intros F s f R inc F' s' f' R' gs l0 n HC H; cbn [chRun] in H.
  - injection H as <- <- <- <- <- <-.
    destruct f as [[[[LP xm] rho] D] b].
    destruct HC as [(P & -> & -> & HS & HI)|(P & -> & -> & HS & HI)].
    + split; [cbn; auto|]. split.
      * destruct HI as (w & Hok & _ & Hl & Hv & _). cbn [maxSN]. rewrite HS.
        destruct (okW_blk _ Hok) as [Hlt _]. rewrite length_app in Hlt. cbn [length] in Hlt.
        rewrite Nat.add_1_r, Hl, Hv in Hlt. unfold sOf; destruct xm; lia.
      * split; [left; exists P; repeat split; assumption|]. apply evstep_refl.
    + split; [cbn; auto|]. split.
      * destruct HI as (w & Hok & _ & Hl & Hv & _). cbn [maxSN]. rewrite HS.
        destruct (okW_blk _ Hok) as [Hlt _]. rewrite length_app in Hlt. cbn [length] in Hlt.
        rewrite Nat.add_1_r, Hl, Hv in Hlt. lia.
      * split; [right; exists P; repeat split; assumption|]. apply evstep_refl.
  - destruct (chO F (Some f) R) as [[[[[inc1 F2] s2] f2] R2]|] eqn:E1; [|discriminate].
    destruct (chRun F2 s2 f2 R2 m) as [[[[[[inc2 F3] s3] f3] R3] gs3]|] eqn:E2; [|discriminate].
    injection H as <- <- <- <- <- <-.
    destruct (chO_sound F s (Some f) R inc1 F2 s2 f2 R2 l0 n HC E1) as (_ & _ & HC2 & R1).
    destruct (IH _ _ _ _ _ _ _ _ _ _ l0 (N.to_nat inc1 + n)%nat HC2 E2) as (HF3 & Hs3 & HC3 & R2').
    split; [exact HF3|]. split; [exact Hs3|]. split; [exact HC3|].
    eapply evstep_trans; [exact R1|].
    replace (N.to_nat (inc1 + inc2) + n)%nat with (N.to_nat inc2 + (N.to_nat inc1 + n))%nat by lia. exact R2'.
Qed.
Definition fsP (F : fam) : nat := match F with FO P _ | FE P _ | FVE P | FVO P => P end.
Fixpoint abRun (F : fam) (s : N) (a : fstate) (R : list run) (m : nat)
  : option (N * fam * N * fstate * list run * list N) :=
  match m with
  | O => Some (0, F, s, a, R, [])
  | S m' =>
    match absF F a R with
    | Some (inc, F2, s2, a2, R2) =>
      match abRun F2 s2 a2 R2 m' with
      | Some (inc', F3, s3, a3, R3, gs) => Some (inc + inc', F3, s3, a3, R3, (headGap R + 4) :: gs)
      | None => None
      end
    | None => None
    end
  end.
Lemma AInv_maxS F s a : AInv F s a -> famOK F /\ (s <= maxSN F)%N.
Proof.
  destruct a as [[[[LP xm] rho] Dv] b]. intros (P & HP & _ & -> & Hv & _ & HI).
  split; [exact (famPT_ok _ _ HP)|].
  destruct HI as (w & Hok & _ & Hl & Hvw & _).
  destruct (okW_blk _ Hok) as [Hlt _]. rewrite length_app in Hlt. cbn [length] in Hlt.
  rewrite Nat.add_1_r, Hl, Hvw in Hlt. pose proof (vOf_max F P xm rho HP Hlt). lia.
Qed.
Theorem abRun_sound m : forall F s a R inc F' s' a' R' gs l0 n, AInv F s a ->
  abRun F s a R m = Some (inc, F', s', a', R', gs) ->
  famOK F' /\ (s' <= maxSN F')%N /\ AInv F' s' a' /\
  cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den R 0inf) -[tm]->*
  cfgR l0 (N.to_nat inc + n) (enc (fst (phiFN F' s'))) (tc (snd (phiFN F' s')) *> den R' 0inf).
Proof.
  induction m as [|m IH]; intros F s a R inc F' s' a' R' gs l0 n HA H; cbn [abRun] in H.
  - injection H as <- <- <- <- <- <-. destruct (AInv_maxS _ _ _ HA) as [HF Hs].
    split; [exact HF|]. split; [exact Hs|]. split; [exact HA|]. apply evstep_refl.
  - destruct (absF F a R) as [[[[[inc1 F2] s2] a2] R2]|] eqn:E1; [|discriminate].
    destruct (abRun F2 s2 a2 R2 m) as [[[[[[inc2 F3] s3] a3] R3] gs3]|] eqn:E2; [|discriminate].
    injection H as <- <- <- <- <- <-.
    destruct (AInv_maxS _ _ _ HA) as [_ Hs].
    destruct (absF_sound F s a R inc1 F2 s2 a2 R2 l0 n Hs HA E1) as (_ & _ & HA2 & R1).
    destruct (IH _ _ _ _ _ _ _ _ _ _ l0 (N.to_nat inc1 + n)%nat HA2 E2) as (HF3 & Hs3 & HA3 & R2').
    split; [exact HF3|]. split; [exact Hs3|]. split; [exact HA3|].
    eapply evstep_trans; [exact R1|].
    replace (N.to_nat (inc1 + inc2) + n)%nat with (N.to_nat inc2 + (N.to_nat inc1 + n))%nat by lia. exact R2'.
Qed.

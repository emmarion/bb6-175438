(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Export b2_to_d1_level2.
From L3 Require Import b2_to_s3_walk e0_to_e0_fastphi e1b_to_e1b_sim8 r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e1b_sim9.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_walk lin3s10_lm.
Definition try_sweep (e : tapeEdge) (v : lmv) : option (rcfg * N) :=
  match vX v with
  | Tp :: T1 :: W =>
    match sweepE [3] W with
    | End K =>
      match popAt e (napp (rle_cells (tc (vT v))) (vR v)) with
      | Some (b, R') =>
        let LL := stack_runs K ++ (S0, 2%N) :: (S1, (vn v + 3)%N) :: vL0 v in
        Some ((B, LL, b, R'), 0%N)
      | None => None
      end
    | _ => None end
  | _ => None
  end.
Lemma try_sweep_sound e : VSound e (try_sweep e).
Proof.
  intros v c' k. unfold try_sweep, readV.
  destruct (vX v) as [|[] [|[] W]]; try discriminate.
  destruct (sweepE [3] W) as [K0 W0|K|] eqn:Hs; try discriminate.
  destruct (popAt e _) as [[b R']|] eqn:P; [|discriminate].
  intros H l r. injection H as <- <-.
  apply (popAt_den _ _ _ _ r) in P. rewrite napp_den, den_app, rle_cells_den in P.
  set (z := tc (vT v) *> den (vR v) (edgeTail e r)).
  assert (H1 : cfgR (den (vL0 v) l) (N.to_nat (vn v)) (Tp :: T1 :: W) z -[tm]->*
               CBr (base (den (vL0 v) l) (3 + N.to_nat (vn v))) K [] z).
  { apply progress_evstep. eapply progress_evstep_trans; [apply st_gadgetr|]. apply sweepE_end. exact Hs. }
  apply multistep_evstep_iff in H1. destruct H1 as [t H1].
  exists t. split; [cbn; lia|].
  unfold denoteAt. rewrite stack_runs_den.
  replace (3 + N.to_nat (vn v)) with (N.to_nat (vn v + 3)) in H1 by lia.
  unfold CBr, z in H1. cbn [rs] in H1. rewrite P in H1. unfold z. rewrite P. exact H1.
Qed.
Definition at_lm9_v e v := match advance e v with Some y => Some y | None => try_sweep e v end.
Lemma at_lm9_v_sound e : VSound e (at_lm9_v e).
Proof.
  intros v d k. unfold at_lm9_v. destruct (advance e v) as [[y j]|] eqn:J.
  - intro H. injection H as <- <-. exact (advance_sound _ _ _ _ J).
  - apply try_sweep_sound.
Qed.
Definition at_lm9 (c : rcfg) : option (rcfg * N) :=
  match mklmv c with Some v => at_lm9_v BlankEnd v | None => None end.
Lemma at_lm9_sound c c' k : at_lm9 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  unfold at_lm9. destruct (mklmv c) as [v|] eqn:E; [|discriminate].
  intro J. change (LB (denoteAt c 0inf 0inf) (denoteAt c' 0inf 0inf) k).
  rewrite (mklmv_den _ _ _ _ E). exact (at_lm9_v_sound BlankEnd _ _ _ J 0inf 0inf).
Qed.
Definition move9 (c : rcfg) : option (rcfg * N) :=
  match at_lm9 c with
  | Some r => Some r
  | None =>
    match lin3d1_sim6.walk_move6 c with
    | Some r => Some r
    | None => macroAt BlankEnd BlankEnd c
    end
  end.
Lemma move9_sound c c' k : move9 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  unfold move9. destruct (at_lm9 c) as [[c1 k1]|] eqn:E.
  - intro H. apply Some_pair_inj in H. destruct H as [<- <-]. apply at_lm9_sound. exact E.
  - destruct (lin3d1_sim6.walk_move6 c) as [[c1 k1]|] eqn:EW.
    + intro H. apply Some_pair_inj in H. destruct H as [<- <-]. exact (lin3d1_sim6.walk_move6_sound _ _ _ EW 0inf).
    + intro H. exists (N.to_nat k). split; [lia|]. exact (macroAt_sound _ _ _ _ _ 0inf 0inf H).
Qed.
End lin3e1b_sim9.

Module lin3s4_sim.
Import lin3b2_rle lin3b2_sim.
Definition mac := rcfg -> option (rcfg * N).
Definition MSound (f : mac) : Prop := forall c c' k, f c = Some (c', k) -> LB (denote c) (denote c') k.
End lin3s4_sim.

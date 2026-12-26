From BusyCoq Require BB62.
From L3 Require lin3e1b_fastphi2 lin3m3_ovf lin3s5_child.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3b2_rle lin3b2_fast lin3e0_sim lin3e0_sim7 lin3e1b_sim9 lin3s4_sim.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition seqM (f g : mac) (c : rcfg) : option (rcfg * N) :=
  match f c with
  | Some (c1, k1) => match g c1 with Some (c2, k2) => Some (c2, (k1 + k2)%N) | None => None end
  | None => None
  end.
Lemma seqM_sound f g : MSound f -> MSound g -> MSound (seqM f g).
Proof.
  intros Hf Hg c c' k. unfold seqM.
  destruct (f c) as [[c1 k1]|] eqn:E1; [|discriminate].
  destruct (g c1) as [[c2 k2]|] eqn:E2; [|discriminate].
  intro H. injection H as <- <-.
  exact (LB_trans _ _ _ _ _ (Hf _ _ _ E1) (Hg _ _ _ E2)).
Qed.
Definition orM (f g : mac) (c : rcfg) : option (rcfg * N) := match f c with Some x => Some x | None => g c end.
Lemma orM_sound f g : MSound f -> MSound g -> MSound (orM f g).
Proof.
  intros Hf Hg c c' k. unfold orM. destruct (f c) as [x|] eqn:E.
  - intro H. injection H as ->. exact (Hf _ _ _ E).
  - apply Hg.
Qed.
Definition resumeGuard (c : rcfg) : bool :=
  match c with
  | (C, LL, S1, RR) =>
    match parse7 RR with
    | Some (Dg, T) =>
      match decodeW Dg T with
      | Some (FE Pb T', rho) =>
          (tail_eqb T tE && Nat.leb 3 Pb && negb (list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho)))%bool
      | _ => false
      end
    | None => false
    end
  | _ => false
  end.
Definition try_resume1 (c : rcfg) : option (rcfg * N) :=
  if resumeGuard c then seqM move9 (orM lin3m3_ovf.try_bcovf lin3s5_child.try_child2) c else None.
Theorem try_resume1_sound : MSound try_resume1.
Proof.
  intros c c' k. unfold try_resume1. destruct (resumeGuard c); [|discriminate].
  apply seqM_sound; [exact move9_sound|].
  apply orM_sound; [exact lin3m3_ovf.try_bcovf_sound|exact lin3s5_child.try_child2_sound].
Qed.

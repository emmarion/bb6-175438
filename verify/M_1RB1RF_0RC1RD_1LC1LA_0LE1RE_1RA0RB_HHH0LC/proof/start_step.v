(* One step of the evaluated runs: a move of a register, or else one step of the machine. And n such steps are a run of the machine. *)
(* The evaluated runs: from the blank tape to the start of level 3, and the
   two runs behind the table of level 3 (level number 1). One step is repeated a fixed number of times. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List PArith.
From L3 Require register_view tape_walk.
From L3 Require Import start_train_move.
Import machine_rules tape_walk register_view.
Section Edge.
(* The tape on the right is blank, or it goes on in an unknown way. *)
Variable e : tapeEdge.
(* One move of a register, or else one step of the machine or one run of equal cells. *)
Definition step (c : rcfg) : option rcfg :=
  match (match mklmv c with Some v => atRegister e v | None => None end) with Some d => Some d | None => macroAt BlankEnd e c end.
Definition Reach c d := forall r, viewAt BlankEnd e c 0inf r -[tm]->* viewAt BlankEnd e d 0inf r.
Lemma step_ok c d : step c = Some d -> Reach c d.
Proof.
  unfold step. intros H r. destruct (match mklmv c with Some _ => _ | None => _ end) as [x|] eqn:E; [|exact (macroAt_sound _ _ _ _ _ _ H)].
  apply Some_inj in H as <-. destruct (mklmv c) as [v|] eqn:V; [|discriminate]. unfold viewAt. rewrite (mklmv_den _ _ _ _ V).
  exact (atRegister_ok _ _ _ E _ _).
Qed.
(* n steps. A step that does not apply leaves the tape as it is. *)
Definition steps (n : positive) (c : rcfg) : rcfg :=
  Pos.iter (fun c => match step c with Some d => d | None => c end) c n.
Theorem steps_ok n c : Reach c (steps n c).
Proof.
  unfold steps. apply Pos.iter_invariant with (Inv := Reach c); [|intro r; apply evstep_refl]. intros d H r.
  destruct (step d) as [d1|] eqn:E; [|exact (H r)]. exact (evstep_trans _ _ _ _ (H r) (step_ok _ _ E r)).
Qed.
End Edge.
Corollary run_blank n c d : steps BlankEnd n c = d -> denoteAt c 0inf 0inf -[tm]->* denoteAt d 0inf 0inf.
Proof. intros <-. exact (steps_ok BlankEnd n c 0inf). Qed.
Corollary run_open n c d : steps OpenEnd n c = d -> forall r, denoteAt c 0inf r -[tm]->* denoteAt d 0inf r.
Proof. intros <-. exact (steps_ok OpenEnd n c). Qed.

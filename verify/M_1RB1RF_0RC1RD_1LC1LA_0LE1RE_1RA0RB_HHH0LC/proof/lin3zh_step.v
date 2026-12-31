(* The evaluated runs: from the blank tape to the start of level 3, and the
   two runs of level 2. One step is repeated a fixed number of times. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List PArith.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c4_to_z09_eng lin3zh_train.
Import ListNotations lin3r_rules lin3b2_rle lin3s10_lm.
(* The first shortcut that applies. *)
Fixpoint first {X} (fs : list (X -> option rcfg)) (x : X) : option rcfg :=
  match fs with [] => None | f :: fs => match f x with Some d => Some d | None => first fs x end end.
Lemma first_ok {X} (P : X -> rcfg -> Prop) fs : Forall (fun f => forall x d, f x = Some d -> P x d) fs ->
  forall x d, first fs x = Some d -> P x d.
Proof.
  induction 1 as [|f fs F _ IH]; intros x d; cbn [first]; [discriminate|].
  destruct (f x) as [y|] eqn:E; [|apply IH]. intro H. apply Some_inj in H as <-. exact (F _ _ E).
Qed.
Section Edge.
(* The tape on the right is blank, or it goes on in an unknown way. *)
Variable e : tapeEdge.
Definition atRegister := first
  [train;              (* cross the markers in front, one after the other *)
   lin3z09_fd.turn e;  (* go down through all levels, or turn as often as the gap pays for *)
   try_round e].       (* turn once *)
Definition step := first
  [fun c => match mklmv c with Some v => atRegister v | None => None end;
   macroAt BlankEnd e].  (* one step of the machine, or one run of equal cells *)
Definition Reach c d := forall r, viewAt BlankEnd e c 0inf r -[tm]->* viewAt BlankEnd e d 0inf r.
Lemma atRegister_ok : VSound e atRegister.
Proof.
  refine (first_ok (fun v d => forall l r, readV v l (edgeTail e r) -[tm]->* denoteAt d l (edgeTail e r)) _ _).
  repeat apply Forall_cons; [exact (train_sound e)|exact (lin3z09_fd.turn_sound e)|exact (try_round_sound e)|constructor].
Qed.
Lemma step_ok : forall c d, step c = Some d -> Reach c d.
Proof.
  refine (first_ok Reach _ _). repeat apply Forall_cons; [| |constructor]; intros c d H r.
  - destruct (mklmv c) as [v|] eqn:E; [|discriminate]. unfold viewAt. rewrite (mklmv_den _ _ _ _ E).
    exact (atRegister_ok _ _ H _ _).
  - exact (macroAt_sound _ _ _ _ _ _ H).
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
Corollary run_blank n c d : steps BlankEnd n c = d -> denote c -[tm]->* denote d.
Proof. intros <-. exact (steps_ok BlankEnd n c 0inf). Qed.
Corollary run_open n c d : steps OpenEnd n c = d -> forall r, lin3d1_sim6.denoteF c r -[tm]->* lin3d1_sim6.denoteF d r.
Proof. intros <-. exact (steps_ok OpenEnd n c). Qed.

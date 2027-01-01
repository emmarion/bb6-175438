(* A register meets the word of an overflowed parent: seven contacts, and the stack that they leave. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List Lia.
From L3 Require digit_pass.
From L3 Require machine_rules register_jump register_round sweep_round sweep_tape tape_walk word_value word_block.

Module child_collision.
Import machine_rules sweep_tape sweep_round register_round digit_pass.
Definition D7 (V : list rt) (r : side) : side := [1;1;1;1;1;1;1] *> rs V r.
(* A register sweeps its body and reaches a frozen word V behind a gap of g <= 3 blanks. It leaves its marks in front of the stack K of the sweep,
   and the child, V after its round, starts behind them. *)
Definition ends (g s : nat) : list nat :=
  match g with 0%nat => [2;2;s] | 1%nat => [3;2;s] | 2%nat => [2;3;S s] | _ => [3;3;S s] end.
Theorem collide g l0 n W s K V Y T' c R : (g <= 3)%nat -> dsc [1%nat] W = DEnd (0%nat :: s :: K) -> sweep [] (1%nat :: V) tE = Some (Y, T', c) ->
  cfgR l0 n (enc (2%nat :: W)) ([0]^^g *> D7 (enc (1%nat :: V)) ([0]^^c *> R)) -[tm]->+ cfgR (ls l0 (ends g (2 + s) ++ sk K ++ [0; 3 + n]%nat)) 2 (enc Y) (tc T' *> R).
Proof.
  intros G S D. eapply progress_evstep_trans; [apply st_gadgetr|]. pose proof (fun r => pass_run W [1%nat] (base l0 (3 + n)) r) as P. rewrite S in P. eapply evstep_trans; [apply P|].
  rewrite app_assoc, !tape_walk.ls_append. change (ls l0 [0; 3 + n]%nat) with (base l0 (3 + n)). generalize (base l0 (3 + n)). intro b.
  eapply evstep_trans; [|exact (sweep_sound [] (1%nat :: V) tE Y T' c (base (ls (ls b (sk K)) (ends g (2 + s))) 2) R D)].
  cbn [sk map enc dt repeat app]. fold (sk K). unfold CBr, D7, base. destruct g as [|[|[|[|]]]]; [| | | |lia]; cbn [ends ls lpow app Str_app rs rc tc];
    generalize (rs (enc V) ([0]^^c *> R)) (ls b (sk K) <* [1]^^(2 + s)); clear; intros r l; es' & l r.
Qed.
End child_collision.

Module child_collision_stack.
Import sweep_tape sweep_round register_round digit_pass register_jump word_block.
Local Open Scope nat_scope.
Lemma WP_split P : 1 <= P -> blk (S P) (Lp (S P) - 1) = pA :: blk P (Lp P - 2).
Proof.
  intro HP. pose proof (word_value.Lp_ge5 P HP). change (Lp (S P)) with (4 * Lp P + 1).
  apply blk_front; unfold restOK; cbn [letterAt]; lia.
Qed.
Definition WP (P : nat) : list ps := blk P (Lp P - 1).
Definition Vpl (P : nat) : list rt := enc (dg (WP P) ++ [0]).
Definition V2pl (P : nat) : list rt := enc (dg (blk P (Lp P - 2)) ++ [0]).
Lemma Vpl_head P : 1 <= P -> Vpl (S P) = T1 :: T0 :: V2pl P.
Proof. intro HP. unfold Vpl, WP. rewrite (WP_split P HP). reflexivity. Qed.
(* The sweep over the word of an overflowed parent leaves a fresh register, one size smaller. *)
Theorem child7_plain P : 1 <= P -> exists e, rnd (blk P (Lp P - 2)) = (blk P (Lp P - 3), false, e) /\
  sweep [] (dg (WP (S P)) ++ [0]) tE = Some (2 :: 0 :: dg (wFresh P) ++ [0], tE, if e then 4 else 0).
Proof.
  intro HP. pose proof (word_value.Lp_ge5 P HP) as HL. destruct (rnd_blk P (Lp P - 2) ltac:(lia)) as [e He]. unfold predw in He.
  rewrite (proj2 (Nat.eqb_neq (Lp P - 2) 0)) in He by lia. replace (Lp P - 2 - 1) with (Lp P - 3) in He by lia. exists e. split; [exact He|].
  unfold WP. rewrite (WP_split P HP). pose proof (word_from [1; 0] (blk P (Lp P - 2)) [] ltac:(repeat constructor) ltac:(discriminate)) as D. rewrite He in D.
  unfold sweep. change (dg (pA :: blk P (Lp P - 2)) ++ [0]) with ([1; 0] ++ dg (blk P (Lp P - 2)) ++ [0]). rewrite (pass_side [] _ _ _ tE (or_intror (or_introl eq_refl)) D).
  rewrite <- (top_blk 3). reflexivity.
Qed.
End child_collision_stack.

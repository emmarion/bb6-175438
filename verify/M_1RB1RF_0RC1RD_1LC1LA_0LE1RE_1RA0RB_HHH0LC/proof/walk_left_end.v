(* The head walks back over the whole stack, turns at the left end of the tape and starts a new register there. *)
From L3 Require register_view tape_walk sweep_round.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require machine_rules sweep_tape.
Import machine_rules sweep_tape sweep_round register_view.
From Coq Require Import List Arith Lia NArith.
Import ListNotations.
Definition Barr0 (v : side) : Q * tape :=
  cfgR 0inf 156 tape_walk.XP
    (tc t1 *> [S0]^^(N.to_nat (tB - 220)) *> tape_walk.mk6 *> returned KA_head v).
(* The ordinary return leaves t zeros, including the two beside the head.
   The left edge consumes the first 220. *)
Theorem leftend_ret_frame K X : sweep_round.CHr (pile K) [] [Tp] X -[tm]->+ Barr0 (returned K X).
Proof.
  eapply evstep_progress_trans; [exact (evstep_trans _ _ _ _ (walk_pile K _ X) (walk_pile KA _ _))|].
  unfold KA, Barr0, KA_head. cbn [app returned].
  replace (N.to_nat (tB - 2)) with (218 + N.to_nat (tB - 220)) by (unfold tB; lia).
  rewrite register_jump.zeros_add. apply tape_walk.leftend_plain.
Qed.

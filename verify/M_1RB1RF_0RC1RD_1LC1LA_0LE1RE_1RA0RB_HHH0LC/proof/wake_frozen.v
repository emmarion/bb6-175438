(* A register that has used up its gap wakes the frozen word in front of it. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require frozen_contact.
From L3 Require Import digit_repair frozen_word.
Import ListNotations.
Import register_state raw_register raw_table frozen_contact_table frozen_contact reading_table.
Import register_round frozen_word register_head touch_word.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
(* A register meets a frozen word of size p at the end of its gap. The word wakes, dies and leaves its train in front of the g blanks that it does not need.
   A head digit becomes one letter, and without one a new head digit appears; the value goes from I to 4 (1 + length Hd) 4^q - 2 I - 4 - 6 Lp p. *)
Theorem wakes_frozen Hd q I p g : hok Hd = true -> (2 <= q)%nat -> (1 <= p)%nat ->
  let V := whole Hd q (I + Z.of_nat (bres I)) in need FromE (bres I) <= V -> V + 16 <= 4 * (Z.of_nat (length Hd) + 1) * p4 q ->
  StepD true (KE, Hd, q, I) (fun r => fzB p ([S0]^^(N.to_nat (wakeNeed p p) + g) *> r)) (train Short p g) (6 * Lp p)
    (KE, match Hd with [] => [1%nat] | _ => [] end, (length Hd + q)%nat, 4 * (1 + Z.of_nat (length Hd)) * p4 q - 2 * I - 4 - Z.of_nat (6 * Lp p)).
Proof.
  intros HH Q P V V0 V1 x G R. destruct (bres_spec I) as (_ & _ & B). pose proof (register_climb.Lp_ge p) as L.
  destruct (contact_raw FromE Hd q I (6 * Lp p) (fun r => fzB p ([S0]^^(N.to_nat (wakeNeed p p) + g) *> r)) (train Short p g) HH Q Logic.I
    (ex_intro _ (fzr p) (ex_intro _ _ (conj (fun r => eq_refl) (frozen_life p (N.to_nat (wakeNeed p p)) g P ltac:(rewrite <- fzcl_eq; apply wake_room; lia))))) ltac:(lia) V0 ltac:(cbn [contact turn]; fold V; lia) x G R)
    as (y & H & i & Ry & Run).
  exists y, H, i. destruct (hok_cases Hd HH) as [->|[->| ->]]; (split; [|exact Run]);
    cbn [next contact turn kind more plus margin_range.zl length] in *; change (p4 1) with 4 in Ry.
  - replace (1 + q - 1)%nat with q in Ry by lia.
    replace ((4 * (2 * p4 q - I) + -8) / 2) with (4 * (1 + Z.of_nat 0) * p4 q - 2 * I - 4) in Ry by lia.
    exact (conj eq_refl (proj2 Ry)).
  - replace ((4 * (4 * p4 q - I) + -8) / 2) with (4 * (1 + Z.of_nat 1) * p4 q - 2 * I - 4) in Ry by lia. exact Ry.
  - replace ((4 * (4 * p4 q - I) + -8) / 2) with (4 * (1 + Z.of_nat 1) * p4 q - 2 * I - 4) in Ry by lia. exact Ry.
Qed.

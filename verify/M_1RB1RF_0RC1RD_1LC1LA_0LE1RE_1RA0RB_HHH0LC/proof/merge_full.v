(* A contact merges with the train in front of it whenever its price leaves 8/15 of a train (full_merge). Neither the digits of the register nor its bank matter.
   The register falls through the train and settles in the first blanks behind it (fall_train.long_fall). *)
From L3 Require fall_early size_costs price_charge_at sweep_tape.
From L3 Require Import row_visit size_regular.
From L3 Require Import row_gaps visit_landing fall_train register_size.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
Import ListNotations.
Import machine_rules register_jump fall_early.
Import row_visit size_costs row_constants price_charge_at.
Local Open Scope Z_scope.

Theorem full_merge P x C : RegSz P -> 0 <= x -> contactOver P (6 * LpN P) x C -> callable P x -> merges P x C.
Proof.
  intros R X0 St Max. unfold callable in Max. pose proof (proj1 R) as Big. pose proof (register_size.four_pos P) as Pp. pose proof (p4_lin P ltac:(lia)) as Lin.
  pose proof (LpN_Z P) as F1. rewrite !register_size.fourS in F1. pose proof (KR_R P R) as KK.
  unfold contactOver in St. rewrite (contact_charge P x R) in St. set (y := 24 * p4 P - chargeAt P x) in *.
  assert (Even : (2 | y)) by (exists (2 * (6 * p4 P - 3 * Z.of_nat P - 4 - x)); unfold y, chargeAt; ring).
  pose proof (PE_exact P) as PE. pose proof (OG_exact P) as OG. cbv zeta in PE, OG.
  assert (V : mergeValue P x = exitV P (S P) y).
  { pose proof (exitV_15 P (S P) y) as V. set (e := exitV _ _ _) in *. replace (S (S P + P)) with (P + S (S P))%nat in V by lia.
    rewrite p4plus, !register_size.fourS in V. unfold y, chargeAt in V. unfold mergeValue. clear - V PE. unfold PEof. lia. }
  unfold merges. replace (PEof P) with (S P + P + 3)%nat by (unfold PEof; lia).
  refine (leaves_from _ _ _ _ _ _ _ (long_fall P P y _ C (long_ample P (S P) y ltac:(lia) ltac:(lia) Even ltac:(unfold y; lia)) _ St) V _ _).
  - rewrite !register_size.fourS. unfold y, chargeAt. pose proof (A_big P R). lia.
  - pose proof (register_cells.mass_formula P) as QK.
    assert (O1 : OGc P - PEc P = 8 * Z.of_N (LpN P) + 11 * Z.of_nat P + 42) by (clear - PE OG F1; lia).
    unfold mergeUnits, mergeValue, PEof, y, chargeAt in *. clear - O1 QK KK F1 Big. lia.
  - intros g l r. apply evstep_refl.
Qed.
(* So does the register that brings this price to the marker in front of the train. *)
Theorem merges_at P x X l R c : RegSz P -> Lands P x -> callable P x ->
  brings P x X l (row_gaps.trailR [(6 * LpN P)%N] R) c -> exists C, c -[tm]->* C (sweep_tape.ls l (btoks [X])) R /\ merges P x C.
Proof.
  intros Reg L Band B. pose proof (proj1 Reg).
  destruct (meet (P := P) (H := (6 * LpN P)%N) ltac:(lia) L (N.le_refl _) B) as (C & M & Run).
  exists C. exact (conj Run (full_merge P x C Reg ltac:(destruct L; lia) M Band)).
Qed.

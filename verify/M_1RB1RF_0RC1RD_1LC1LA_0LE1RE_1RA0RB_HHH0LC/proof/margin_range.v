(* The width of a register's range and the largest cost of one reading. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require register_head register_jump register_residue register_state.
Import ListNotations.
Import register_head register_state register_residue.
Local Open Scope nat_scope.
Definition Mg (s : sst) (m : Z) : Prop :=
  let '(k, Hd, q, Iv) := s in
  match Hd with
  | [] => (m <= Iv <= 2 * p4 q - m)%Z \/ (2 * p4 q + m <= Iv <= 4 * p4 q - m)%Z
  | [hd] => hd <= 1 /\ (m <= Iv + Z.of_nat hd * (4 * p4 q) <= 4 * p4 q - m)%Z
  | _ => False
  end.
Lemma Mg_hok k Hd q Iv m : Mg (k, Hd, q, Iv) m -> hok Hd = true.
Proof. destruct Hd as [|h [|? ?]]; cbn [Mg]; intro M; [reflexivity|apply Nat.leb_le; lia|contradiction]. Qed.
Definition zl (s : sst) : Z := let '(k, Hd, q, Iv) := s in match Hd with [] => (2 * p4 q)%Z | _ => (4 * p4 q)%Z end.
Definition BQ (q : nat) : Z := (104 * Z.of_nat q + 456)%Z.
(* THE RANGE OF A GAP: a register of size P reads the gap g. Six blanks pay for every reading, and the value has room for g. *)
Definition ranged P (g:N) : Prop := (6<=Z.of_N g<=64*p4 P)%Z.
Lemma ranged_up P Q g : (P<=Q)%nat -> ranged P g -> ranged Q g.
Proof.
 intros L (A & B). split;[exact A|]. refine (Z.le_trans _ _ _ B (Zmult_le_compat_l _ _ 64 _ ltac:(lia))). rewrite !p4_eq. apply Z.pow_le_mono_r;lia.
Qed.
Lemma six_res j : rN (6 * register_jump.LpN j) = 2.
Proof. unfold rN. pose proof (register_residue.LpN_m4 j). lia. Qed.

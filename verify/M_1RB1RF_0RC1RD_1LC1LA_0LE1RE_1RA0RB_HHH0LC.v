(* BB(6) holdout #175438, 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC, called L3 in the files.
   THE STATEMENT: this 6-state, 2-symbol Turing machine never halts when started on the blank tape.
   This file says what the machine, the blank tape, a step and halting are, states the theorem, and prints what it rests on.
   The definitions (TM, step, multistep, halted, halts, TM_from_str) are those of BusyCoq: verify/TM.v, verify/BB62.v, verify/Individual62.v.
   The last file of the proof is lin3ybc_final.v; the README in the proof's folder says how to build everything. *)
From BusyCoq Require Import Individual62.
From Coq Require Import String.
From L3 Require lin3ybc_final.

Definition tm : TM := TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC"%string.

(* The machine as a table: (state, symbol read) -> (symbol written, direction, next state). State F reading 0 is the only missing entry. *)
Theorem machine_table :
  tm (A,S0) = Some (S1,R,B) /\ tm (A,S1) = Some (S1,R,F) /\
  tm (B,S0) = Some (S0,R,C) /\ tm (B,S1) = Some (S1,R,D) /\
  tm (C,S0) = Some (S1,L,C) /\ tm (C,S1) = Some (S1,L,A) /\
  tm (D,S0) = Some (S0,L,E) /\ tm (D,S1) = Some (S1,R,E) /\
  tm (E,S0) = Some (S1,R,A) /\ tm (E,S1) = Some (S0,R,B) /\
  tm (F,S0) = None          /\ tm (F,S1) = Some (S0,L,C).
Proof. repeat split. Qed.

(* The start c0: state A, 0 under the head, and 0 everywhere to the left and to the right. *)
Theorem start_blank : c0 = (A, (const S0, S0, const S0)).
Proof. reflexivity. Qed.

(* To halt is to reach, after some number n of steps, a configuration without a next step ... *)
Theorem halts_means : halts tm c0 <-> exists n c, c0 -[tm]->> n / c /\ halted tm c.
Proof. reflexivity. Qed.

(* ... and that is: state F with the head on 0. *)
Theorem halted_means q l s r : halted tm (q, (l, s, r)) <-> q = F /\ s = S0.
Proof.
  split; [intro H; destruct q, s; try discriminate H; split; reflexivity | intros (-> & ->); reflexivity].
Qed.

(* THE THEOREM. *)
Theorem never_halts_text : ~ halts (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC"%string) c0.
Proof. exact lin3ybc_final.never_halts. Qed.

(* The same said without "halts": for every number n there is a configuration that the machine reaches after exactly n steps. *)
Theorem runs_forever : forall n, exists c, c0 -[tm]->> n / c.
Proof. exact lin3ybc_final.runs_forever. Qed.

(* The theorem in BusyCoq's usual form. *)
Theorem nonhalt : ~ halts tm c0.
Proof. exact never_halts_text. Qed.

(* The definitions used above, as Coq has them. *)
Print TM.
Print step.
Print multistep.
Print halted.
Print halts_in.
Print halts.
Print c0.
Print tape0.
Print const.
Print move_left.
Print move_right.

(* What everything rests on: "Closed under the global context" means no axiom. *)
Print Assumptions nonhalt.
Definition whole_statement :=
  (machine_table, start_blank, halts_means, halted_means, never_halts_text, runs_forever, nonhalt).
Print Assumptions whole_statement.

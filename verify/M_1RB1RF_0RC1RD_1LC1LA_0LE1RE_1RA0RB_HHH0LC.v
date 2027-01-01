(** * BB(6) holdout #175438. The proof is in the folder of the same name. *)
(** Proof directed by Eric Marion (https://github.com/emmarion) and written by AI: Claude (Anthropic), Astra (OpenAI) and Kimi (Moonshot AI). *)
From BusyCoq Require Import Individual62.
From Coq Require Import String.
From L3 Require lin3ybc_final.

Definition tm := Eval compute in (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").

Theorem nonhalt: ~halts tm c0.
Proof. exact lin3ybc_final.never_halts. Qed.

Print Assumptions nonhalt.

(* The six ways in which a register meets a frozen word, as rows of a table. *)
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require reading_table.
From L3 Require register_jump register_state register_residue.
Import register_state register_residue reading_table.
Local Open Scope nat_scope.

(* Six ways to meet a frozen word. Even K1 and V at 1
   use the same shorter train. *)
Inductive contactType := FromE | FromOdd | FromEven | FromV1 | FromV2 | FromV3.
Definition sourceK t := match t with FromE => KE | FromOdd | FromEven => K1 | _ => KV end.
Definition accepts t b : Prop :=
  match t with FromE => True | FromOdd => b=1 \/ b=3 | FromEven => b=0 \/ b=2
             | FromV1 => b=1 | FromV2 => b=2 | FromV3 => b=3 end.
(* what the wake does to the register, as a row of the table of the words *)
Definition contact t : row := match t with
  | FromE => Row KE true 1 (-8) | FromOdd => Row K1 true 1 (-56) | FromEven => Row KE false 1 5
  | FromV1 => Row KE true 0 5 | FromV2 => Row KE true 0 10 | FromV3 => Row KE true 0 13 end.
(* the next residue: it is the one of an ordinary gap *)
Definition nextB t := match t with FromOdd => 0 | FromEven => 1 | FromV1 => 5 | _ => 4 end.
Definition train_size t p := match t with FromEven | FromV1 => p-1 | _ => p end.

(* The residue depends on the gap too: the row alone does not give it. *)
Definition contactResidue t b c room : Prop :=
  forall I, bokP b (bres I) ->
    accepts t (bres I) /\ forall w, bokP c (bres (valueOf (contact t) (8*w) I room)).
Lemma contact_residue t b p : (forall d, bokP b d -> accepts t d) -> contactResidue t b (nextB t) (Z.of_N (6 * register_jump.LpN p)).
Proof.
  intros C I E. specialize (C _ E). split; [exact C|]. intro w. pose proof (LpN_m4 p).
  destruct t; unfold valueOf; cbn [contact turn more plus accepts nextB] in *; rewrite ?p4_0, ?p4_1; unfold bokP, bres in *; lia.
Qed.

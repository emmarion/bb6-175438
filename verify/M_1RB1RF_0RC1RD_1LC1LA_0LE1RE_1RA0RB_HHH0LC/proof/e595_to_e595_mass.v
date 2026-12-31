(* 1 former file, as a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e270_to_e615_leaf e318_to_i23_rows e39_to_w48_pow ex6_to_ex6_wave h17_to_x17_mark.
Unset Lia Cache. Unset Nia Cache.

Module lin3x17_row.
Import lin3e41_tow lin3e42_fast lin3h32_line.
Local Open Scope nat_scope. Local Open Scope Z_scope.
(* The first and last prices bound a prefix. Every value up to the
   current marker passes the marker test. *)
Definition rowPrefix (e:ldat) (W r:Z) (U:nat) : Prop :=
 LvD e /\ RegA (dP e) /\ 0<=W /\ lin3e587_edge.inRange e r U /\
 lin3e573_order.capital e r=W /\
 (forall u j, (2*j<=u)%nat ->
   dlo e<=lin3e573_order.valueAt e r u j<=dM e -> okG e (lin3e573_order.valueAt e r u j)).
(* At every entry of the table, the root included, a carried opening
   mass passes the marker tests of the whole prefix. *)
Theorem carried_prefix k i r U : (3<=k)%nat -> (i<=k+4)%nat ->
 let d:=mkLd k i in let W:=lin3e573_order.capital d r in
 0<=W -> lin3ex6_wave.carried k i W -> lin3e587_edge.inRange d r U -> rowPrefix d W r U.
Proof.
 intros K I d W Pos Carried Range. pose proof (proj1 (lin3ex6_wave.tower_descriptor k i K I)) as D.
 split;[exact D|]. split;[exact (regA_PL k (S i) ltac:(lia))|]. split;[exact Pos|]. split;[exact Range|]. split;[reflexivity|].
 intros u j J. exact (lin3ex6_wave.carried_ok k i W K I Carried u j _ ltac:(lia) (lin3e573_order.mass_mark d r u j D ltac:(lia))).
Qed.
End lin3x17_row.

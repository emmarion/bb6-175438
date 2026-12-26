From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e9_inv.
Import ListNotations.
From Coq Require Import String.
From L3 Require Import lin3e344_train lin3e20_zone lin3e338_segment lin3e336_rows lin3e111_item lin3e123_chk.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Definition cap_train P j R gf T :=
 exists gs G, R=trailRuns (gs++[G]) (runsB P (Some gf) T) /\
 List.length gs=j /\ marks_ok P gs /\ end_high P G.
Definition cap_classes P j :=
 repeat (JMc 3 (2*Z.of_nat P+4) (2*Z.of_nat P+5)) j ++
 [JMc 1 (4*Z.of_nat P+8) (4*Z.of_nat P+9)].
Lemma read_cap P j R gf T :
 cap_train P j R gf T -> SectionR (cap_classes P j) R (runsB P (Some gf) T).
Proof.
 intros (gs & G & -> & <- & M & E).
 exists (map XM (gs++[G])). split.
 - rewrite trailRuns_den. induction gs as [|x xs IH];[reflexivity|].
   cbn [app map trailR itemsV]. rewrite (IH (Forall_inv_tail M)). reflexivity.
 - clear - M E. induction M as [|x xs B M IH].
   + constructor;[exact E|constructor].
   + unfold cap_classes in *. cbn [List.length repeat app map]. constructor;assumption.
Qed.

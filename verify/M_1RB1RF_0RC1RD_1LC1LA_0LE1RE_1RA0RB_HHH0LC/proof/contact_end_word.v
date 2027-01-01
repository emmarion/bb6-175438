(* What a sweep does when its run ends at one of the two words Dd and Db that close a train. *)
From L3 Require tape_walk train_left sweep_round.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require machine_rules sweep_tape register_round.
Import machine_rules sweep_tape sweep_round register_round tape_walk train_left.
From Coq Require Import List Arith.
Import ListNotations.
(* What the sweep does at the end of its run when it meets one of the
   two words that close a train, Dd and Db.  The stack K and the tape r
   behind the word are free, so each case is one short run.  Behind one
   blank the register turns before it has read all of Dd: the first zero
   of the word is filled, and Dd1 is what the next round meets. *)
Local Open Scope nat_scope.
Definition Dd1 : list Sym := [S1;S1;S1;S1;S1;S1;S0;S1;S1].
Ltac word_run l K r := unfold CBr, CHr; cbn [ls rs tailOf Nat.add];
  let L := fresh "L" in set (L := ls l K);
  cbv [Dd1 Dd Db tc rc rs repeat app lpow Str_app]; es' & L r.
Lemma t1_Dd l K r : CBr l K [] (tc t1 *> Dd *> [S0]^^4 *> r) -[tm]->*
  CHr l (2 :: 2 :: 2 :: K) [Tp; Tp; T1; T0] (tc tE *> r).
Proof. word_run l K r. Qed.
Lemma t1_Dd1 l K r : CBr l K [] (tc t1 *> Dd1 *> [S0]^^4 *> r) -[tm]->*
  CHr l (2 :: K) [Tp; Tp; T1; T0] (tc tE *> r).
Proof. word_run l K r. Qed.
Lemma t1_Db l K r : CBr l K [] (tc t1 *> Db *> [S0]^^4 *> r) -[tm]->*
  CHr l (2 :: K) [Tp; Tp; T1; T0; T0] (tc t11 *> r).
Proof. word_run l K r. Qed.
Lemma t1_mark d l K r : d <= 1 -> CBr l (2 + d :: K) [] (tc t1 *> [S0]^^1 *> mk6 *> [S0]^^4 *> r) -[tm]->*
  CHr l K (repeat Tp (2 + d) ++ [T1; T0; T0]) (tc t1 *> r).
Proof. intro Hd. destruct d as [|[|d]]; [| |lia]; cbn [Nat.add]; unfold CBr, CHr; cbn [ls]; set (L := ls l K);
  cbv [mk6 tc rc rs repeat app lpow Str_app]; es' & L r. Qed.
Ltac low_digits x g := let C := fresh in assert (C : (x = 0 \/ x = 1) /\ (g = 2 \/ g = 3)) by lia; destruct C as [[-> | ->] [-> | ->]].
Lemma v_Dd1 x l K r : x <= 1 -> CBr l K [] (tc (tailOf x) *> [S0]^^1 *> Dd *> r) -[tm]->*
  CHr l K (repeat Tp (x + 2) ++ [T1]) (tc t1 *> Dd1 *> r).
Proof. intro Hx. destruct x as [|[|x]]; [| |lia]; word_run l K r. Qed.
Lemma v_Dd x g l K r : x <= 1 -> 2 <= g <= 3 -> CBr l K [] (tc (tailOf x) *> [S0]^^g *> Dd *> [S0]^^4 *> r) -[tm]->*
  CHr l (2 :: 2 :: 2 :: 2 + (x + (g + 2)) :: K) [Tp] (tc t0011 *> r).
Proof. intros Hx Hg. low_digits x g; word_run l K r. Qed.
Lemma v_Db x g l K r : x <= 1 -> 2 <= g <= 3 -> CBr l K [] (tc (tailOf x) *> [S0]^^g *> Db *> [S0]^^4 *> r) -[tm]->*
  CHr l (4 :: 2 :: 2 + (x + (g + 2)) :: K) [T1] (tc t1 *> r).
Proof. intros Hx Hg. low_digits x g; word_run l K r. Qed.

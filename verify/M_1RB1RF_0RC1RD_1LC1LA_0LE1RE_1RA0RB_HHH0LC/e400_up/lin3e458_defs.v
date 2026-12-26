From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e123_chk lin3e123_data lin3e332_fast lin3e332_schedule lin3e451_plan lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition ahead := [send 6 7842 2;send 6 7842 3;send 6 7842 4;send 6 7842 5;L6K 6].
Definition named_walk := schedule 6 6976 1740 (L6K 6) [] (tl six_plan).
Definition last_gap := Z.to_N ((14-quick 6 6976 1742)/3).
Definition first6 := firstn 434 (tl (a6_xs 0)).
Definition input6 : cst := (KE,1,1,157009%N,999999992%Z).
Definition output6 : cst := (KE,1,1,27415251%N,999993676%Z).
Lemma classes_fold : cchk input6 first6 = Some output6.
Proof. vm_compute. reflexivity. Qed.
Definition noB x := match x with JOc (OBb _ _ _ _) => false | _ => true end.
Lemma classes_free : Forall fzI first6.
Proof.
 assert (F:forallb noB first6=true) by (vm_compute;reflexivity).
 rewrite forallb_forall in F. apply Forall_forall. intros x X. specialize (F x X).
 destruct x as [[| |]|];[exact I|discriminate|exact I|exact I].
Qed.

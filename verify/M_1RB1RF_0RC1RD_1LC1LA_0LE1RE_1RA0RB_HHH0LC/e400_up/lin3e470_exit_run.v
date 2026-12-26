From L3 Require lin3e469_exit_run.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e459_join lin3e465_sweep lin3e470_plan lin3e470_length lin3e470_bare lin3e51_wakef lin3e470_exit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Theorem blank_terminal6 :
 exists r total, r<4 /\ terminal_credit r total /\
 reaches6 (after_loose r) (fzB terminal6 0inf) total.
Proof.
 destruct lin3e469_exit_run.blank_last6 as (rest & z & Credit & Run).
 pose proof Credit as (base & _ & _ & L & _).
 destruct (loose_end _ _ L) as (R & r & M & A & Word).
 destruct (apply_section _ _ _ _ _ _ (loose_test r M)
    (Forall_cons (loose6 (Z.of_nat r)) I (Forall_nil _)) A Run) as (its & Eq & F & End).
 rewrite Word in Eq,End.
 exists r. eexists. split;[exact M|]. split;[|exact End].
 exists rest,z,its. exact (conj Credit (conj Eq (conj F eq_refl))).
Qed.

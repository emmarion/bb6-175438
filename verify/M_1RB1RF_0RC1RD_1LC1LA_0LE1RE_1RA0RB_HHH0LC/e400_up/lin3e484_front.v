From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3w_wipe lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e205_turn lin3e480_early lin3e484_both lin3e484_pre lin3e484_aligned lin3e212_merge.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem before_next ka i l r :
 6<=ka -> S i<=i0K ka ->
 input ka (i+2) (Z.to_nat (amount ka i)) l r -[tm]->+
 before_child ka (i+2) l r.
Proof.
 intros K J. destruct (le_dec (i+3) (i0K ka)) as [H|H].
 - exact (pre_pair ka i l r ltac:(lia) H).
 - exact (join_pair ka i (i+2-i0K ka) 9 l r K J ltac:(lia)
    (proj2 (fits_open ka K)) ltac:(lia)).
Qed.
Lemma open_walk l t m r :
 walkS l [Z.to_N t] (N.of_nat (5+m)) r =
 lin3w_wipe.CHr l [2;Z.to_nat t] [Tp] ([S0]^^(m+3) *> r).
Proof.
 unfold walkS,lin3w_wipe.CHr. rewrite Nat2N.id.
 replace (5+m) with (S (S (m+3))) by lia.
 replace (Z.to_nat t) with (N.to_nat (Z.to_N t)) by lia. reflexivity.
Qed.

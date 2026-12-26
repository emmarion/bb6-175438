From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e96_ind.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e72_ind lin3e91_irr lin3e112_cls lin3e112_join lin3e202_five lin3e356_opening lin3e9_unit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition first_death :=
 gDeath 3 (seqL 2) (Fb0of 1 (aEBN 1 0%N)) (dtsN (S (qE 1))).
Definition blank_width :=
 opening_width 1 (N.to_nat rear) first_death (cQ (S (P0K 5))).
Lemma base_pos ka : 1<=P0K ka.
Proof. unfold P0K. lia. Qed.

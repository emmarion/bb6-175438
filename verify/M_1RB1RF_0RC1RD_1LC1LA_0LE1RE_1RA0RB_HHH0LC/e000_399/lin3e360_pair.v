From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3w_wipe lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e196_born lin3c3_marker lin3e205_turn lin3e38_lvk lin3e205_arrival lin3e205_pair lin3e208_value lin3e197_span lin3e226_descent lin3e356_width lin3e360_gap lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition offsetE ka i c :=
 (Z.of_nat (gap4 ka i (Z.to_nat (startCost ka)) c)-startCost ka)%Z.
Definition sentE ka i c :=
 (Z.of_nat (pair_width ka i) - offsetE ka i c + arriveV ka i +
    p4 (S (baseE ka)) - 4*Z.of_nat (baseE ka) - 7)%Z.
Definition leftE ka i c v :=
 (Z.of_nat v+offsetE ka i c-exitCost (baseE ka) (arriveV ka i))%Z.
Theorem early_descent ka i v :
 3<=ka -> S i<=i0K ka -> (64*p4 (baseE ka)<=Z.of_nat v)%Z ->
 exists c y b, birth_cost (P0K ka) c /\ c<=4 /\
 (Z.of_nat y=sentE ka i c /\ p4 (baseE ka)<=Z.of_nat y)%Z /\
 (Z.of_nat b=leftE ka i c v /\ 16*p4 (baseE ka)<=Z.of_nat b)%Z /\
 forall l r, input ka i v l r -[tm]->+
 lin3w_wipe.CHr l [2;y] [Tp] (lin3e197_span.behind (baseE ka) b (mk6 *> r)).
Proof.
 intros H J V.
 pose proof (proj1 (deep_gap ka i 0 v H J ltac:(lia) V)) as D.
 destruct (lin3e205_pair.pair ka i v H J D) as (c & X & n & B & C & L & E & Run).
 pose proof (proj2 (deep_gap ka i c v H J C V)) as Gap.
 pose proof (shift_gap ka i c v H J C D) as Shift. cbv zeta in Shift.
 pose proof (arrival_width _ _ _ _ _ _ Run) as A.
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as F. rewrite <-p4_eq in F.
 pose proof (high_value ka i H J).
 pose proof (train_descent (baseE ka) (arriveV ka i) X (gap4 ka i v c)
   ltac:(unfold baseE;lia) L E ltac:(unfold baseE;lia) Gap) as T.
 destruct (T 0inf n 0inf) as (y & b & _ & Y & Lo & R & Low).
 exists c,y,b. split;[exact B|]. split;[exact C|].
 split;[split;[unfold sentE,offsetE;unfold exitToken in Y;lia|exact Lo]|].
 split;[split;[unfold leftE,offsetE;lia|exact Low]|].
 intros l r. eapply progress_trans;[exact (Run l r)|].
 destruct (T l n (mk6 *> r)) as (z & j & Path & Z & _ & K & _).
 replace y with z by lia. replace b with j by lia. exact Path.
Qed.

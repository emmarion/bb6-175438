From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3w_wipe lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e196_born lin3c3_marker lin3e204_end lin3e203_ret lin3e209_supply lin3e209_drop lin3e204_marker lin3e356_width lin3e356_drop lin3e212_bill lin3e205_turn lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem two_sum ka i x y u :
 3<=ka -> S (S (S i))<=i0K ka -> (0<atV ka i)%Z ->
 (4*power (tsize (P0K ka))<=Z.of_nat y)%Z ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 forall l r, exists c v, birth_cost (P0K ka) c /\ c<=4 /\
 (p4 (S (tsize (P0K ka)))<=Z.of_nat v<=3*p4 (S (tsize (P0K ka))))%Z /\
 ((Z.of_nat v+Z.of_nat (afterV ka i x y u c)) mod 4=
   (Z.of_nat u+Z.of_nat (pair_width ka (S (S i)))+Z.of_nat y-2) mod 4)%Z /\
 input ka (S (S i)) u l (restE (S (PbK ka)) (endI ka i x y) r) -[tm]->+
 lin3w_wipe.CHr l [2;v] [Tp]
  (end_train (tsize (P0K ka)) (afterV ka i x y u c) (mk6 *> r)).
Proof.
 intros H J V Y U l r.
 destruct (metered ka _ u H J U) as (c & X & n & M & F & Sx & E & N0 & P).
 destruct (drop_sum ka i x y u c X n H J V Y U F Sx E N0 l r)
    as (v & R & Cong & D).
 exists c,v. split;[exact M|]. split;[exact F|]. split;[exact R|]. split.
 - pose proof (arrival_width _ _ _ _ _ _ P) as Mass. clear - Mass Cong. lia.
 - eapply progress_evstep_trans;[apply P|exact D].
Qed.

From L3 Require lin3b1_jump lin3e190_merge lin3e233_mark lin3e233_middle lin3e394_cross lin3e394_odd lin3e620_mass lin3e93_sweep lin3t_round.
From L3 Require Import lin3e233_middle.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e233_mark lin3e394_cross lin3e394_odd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e190_merge lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e237_value.price3 p4.
From L3 Require Import lin3e620_mass.
Local Open Scope Z_scope.
Definition fundedDrop q e b r c l s G :=
 exists j, Z.of_nat j<=76*p4 q /\ lin3e233_middle.middle q (atOdd q s G) /\
 before_drop q (e-2) (atOdd q s G) j l b r c.
Lemma price_drop q e b r c l s m G :
 scales3 q (e-2) ->
 Z.of_nat (mass (FO q t1) s (N.to_nat m) (N.to_nat G))<=8*p4 q ->
 after_db q e b r c l s m G -> fundedDrop q e b r c l s G.
Proof.
 intros Scale B (W & R & M & D).
 pose proof (lin3e620_mass.odd_upper _ _ _ _ _ Scale M R) as Cap.
 match type of D with before_drop _ _ _ ?j _ _ _ _ =>
   exists j;split;[|exact (conj M D)] end.
 lia.
Qed.

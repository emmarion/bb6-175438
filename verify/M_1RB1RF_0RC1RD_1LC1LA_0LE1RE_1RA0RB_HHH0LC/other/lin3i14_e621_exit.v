From BusyCoq Require TM.
From L3 Require lin3e233_mark lin3e233_train lin3e25_body lin3e366_train lin3e401_scale lin3e605_split lin3e620_drop lin3e621_exit lin3e93_sweep lin3i10_pay lin3i14_e476_step lin3i14_e612_all lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e605_split lin3i14_e476_step lin3e233_mark lin3e366_train lin3e401_scale lin3e233_train.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.bigToken lin3e224_rear.carryData lin3e281_clear.cleared lin3e41_tow.zoneT lin3e525_bridge.freeAt.
From L3 Require Import lin3i14_e612_all lin3e620_drop lin3e25_body lin3e621_exit.
Local Open Scope nat_scope.
Theorem all_payments bare u q e b c l a G :
 let z:=sizeD q (e-2) in let p:=farSize bare u in let r:=snd (exitRear bare u z (b mod 4)) in
 64<=u-2 -> scales3 q (e-2) -> far_scale z p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 fundedDrop q e b (right_at bare u) c l a G ->
 Fin r /\ exists v dst, 1<=v /\ exitBand u z v /\ c -[tm]->+ dst /\ exitForm l v r dst.
Proof.
 destruct bare.
 - exact (lin3i10_pay.ice_payments u q e b c l a G).
 - exact (lin3e621_exit.all_payments false u q e b c l a G).
Qed.

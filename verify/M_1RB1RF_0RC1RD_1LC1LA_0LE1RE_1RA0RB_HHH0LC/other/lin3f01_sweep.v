From L3 Require lin3e221_loop lin3f01_enter lin3f01_site.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3f01_enter lin3f01_site.
Local Open Scope nat_scope.
Local Opaque lin3f01_trail.headFits lin3f01_trail.tailAt.
Lemma data_index n q rear mode h a t g R :
 let ka:=level n in let k:=18+4*q in
 tailData n q rear mode h a t g R -> a=trailIndex ka h /\ k<=h<=k+3.
Proof.
 intros ka k (A & s & m & _ & H). split;[exact A|]. cbv zeta in H.
 destruct mode;try (destruct H as (H & _);fold k in H;lia). destruct H.
Qed.

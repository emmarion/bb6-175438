From L3 Require lin3e105_skel.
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
From L3 Require Import lin3e223_token lin3e368_origin lin3e35_kap lin3e223_place lin3e51_wakef lin3e220_choice lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition mergePrice n q s mm :=
 let k:=level n in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 let w:=lowerGap k j d (bigToken s mm) in let p:=2*PK k+3 in
 let g:=N.of_nat (countM k (j+2) (2+S d)+3) in
 let cr:=N.of_nat (residueM k (j+2) (2+S d) w) in
 lin3e105_skel.rN g=3 /\ (Z.of_N g<=64*p4 (upperP k))%Z /\
 bchk p cr=true /\ (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z.

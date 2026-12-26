From BusyCoq Require Helper.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e279_rows lin3e366_train lin3m2_ahalf lin3e93_sweep.
Local Open Scope nat_scope.
Definition bare_size ds h := sizeD (child_size ds) (h-2).
Definition installed_bare ds h v R :=
 let f:=bare_size ds h in
 WOv f *> 0inf=den R 0inf /\ (2<=v)%N /\ (p4 f<=4*Z.of_N (v-2))%Z.

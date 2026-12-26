From L3 Require lin3e203_ret lin3e366_join lin3e371_drain lin3e371_row lin3e373_return.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e371_row lin3e203_ret lin3e373_return lin3e371_drain lin3e366_join.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition paidRear ka r h Rt :=
 let e:=throughD ka (depthD ka) in stored e h r Rt /\ (2*power (jumpSize ka e)<=Z.of_nat h)%Z.
Local Opaque power lin3e93_sweep.p4 lin3e137_cnt.cntA lin3e35_kap.P0K lin3e35_kap.PK depthD.

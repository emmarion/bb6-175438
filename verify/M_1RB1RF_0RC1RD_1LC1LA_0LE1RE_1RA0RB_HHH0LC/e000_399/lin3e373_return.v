From BusyCoq Require Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e203_ret lin3e230_fire lin3e366_train.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition jumpSize ka e:=sizeD (third ka) (e-2).
Definition jumpRear ka e h r Rt := mk6 *> end_train (jumpSize ka e) h r=den Rt 0inf.

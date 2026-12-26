From L3 Require lin3e334_record.
From Coq Require Import List Arith NArith ZArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e259_block.currentR lin3e137_cnt.cntA.
Local Opaque lin3e137_cnt.cntA.
From L3 Require Import lin3e334_record.
Local Open Scope nat_scope.
Local Opaque lin3e259_block.indexAt lin3e259_block.waitingAt lin3e96_ind.Lres.
Local Opaque emitted.
Local Opaque lin3e96_ind.nnL lin3e94_trunc.TrS.
Definition placed5 := emitted 5 8 201.

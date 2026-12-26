From L3 Require lin3e137_cnt lin3e268_profile lin3e284_shelf lin3e312_block lin3e313_five lin3e319_cut lin3e322_return_run lin3e336_rows lin3e340_class lin3e340_dated lin3e38_lvl.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e137_cnt lin3e312_block lin3e284_shelf lin3e268_profile lin3e313_five.
From Coq Require Import String.
From L3 Require Import lin3e319_cut lin3e340_class lin3e336_rows lin3e38_lvl.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent lin3e259_block.currentR.
Local Opaque mark lin3e261_pay.payment lin3e259_origin.recover lin3e257_gate.outR.
Local Opaque lin3e283_live.DatedInv lin3e41_tow.InvLd lin3e41_tow.Firstd.
From L3 Require Import lin3e340_dated.
Theorem actual_payment : mark (PL 5 2) paid195.
Proof.
 destruct (proj2 (proj2 lin3e322_return_run.blank_paid)) as (l & Rt & top & mid & contact & _ & T & _).
 pose proof (dated_budget 1 (cntA 2 true) l Rt stack5 8 stamp5 195 top mid T) as J.
 pose proof (shelf_ok 1 true 195 8 1 14 15 0 3 12 13 3 1
    ltac:(clear;vm_compute;lia) J) as L.
 exact (tower_mark 1 (cntA 2 true) l Rt 3 8 stamp5 195 top mid row5 [higher 5 14 15 0 0]
    res5 L T (proj1 five_send) (proj1 (proj2 (proj2 five_send)))).
Qed.

From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e263_rule lin3e259_block lin3e263_live lin3e264_layout.
Local Open Scope nat_scope.
Definition compactInv n N l Rt d f profile A b Q top :=
 LiveInv n N l Rt (layout d f profile b Q) A 1 b Q top.
Definition advanceTop ka d f profile A b Q top :=
 topAfter (layout d f profile b Q) (profile (extraCount b Q)) (established A 1 b) Q
    (currentR ka A Q) top.
Local Opaque extra topAfter currentR LiveInv.

From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e228_free lin3e227_relay.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e221_loop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition TowerAt n N k i t l Rt ds ss c :=
 let ka:=level n in
 TInv ds ss /\
 (match ss with []=>False | s::_=>Aligned ka i t s end) /\
 Relay n N k i t l (denZ (upperP ka) (zoneT ds ss []) Rt) c.

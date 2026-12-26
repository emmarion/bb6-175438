From L3 Require lin3e221_loop lin3e257_measured lin3e263_age lin3e283_live lin3e283_request lin3e284_shelf lin3e307_dates lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e263_age lin3e221_loop lin3e283_live lin3e283_request lin3e257_measured lin3e284_shelf.
Import ListNotations.
From L3 Require Import lin3e307_dates.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_scheme.rows_at lin3e227_relay.balanceAt lin3e255_base.TowerAt.
Lemma set_lag n N l Rt v f p m A b Q top c k j :
 let d:=lowD (level n) v in let ds:=shelf d f p m in
 TowD ds -> DatedInv n N l Rt ds A (delayed A b m k) Q top c ->
 DatedInv n N l Rt ds A (delayed A b m j) Q top c.
Proof.
 intros d ds H [T R].
 refine (enter_dated n N l Rt _ _ _ _ _ A _ Q top c H _ R).
 exact (shift_schedule ds _ Q top (established A 1 b) (S m) k j (shelf_length d f p m) T).
Qed.

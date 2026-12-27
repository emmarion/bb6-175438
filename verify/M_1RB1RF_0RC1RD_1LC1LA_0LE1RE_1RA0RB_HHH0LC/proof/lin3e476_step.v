From L3 Require Import c3_to_d28_climb e227_to_e610_mature e239_to_e506_start e48_to_e88_norm e74_to_e196_spill.
From L3 Require lin3e51_wake.
From Coq Require Import List Arith ZArith NArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e472_return.
Import lin3e96_ind lin3e366_join lin3e371_drain lin3e373_return lin3e472_return.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* The two far sides of a regular entry: false = the swept tail, true = the frozen train a stopped register leaves (ice).
   The swept side is the default (far_plain): a theorem outside a [Section Far] that does not name the side speaks about the swept side.  A statement about the ice must write (ic:=true) at every name that takes the side
   (right_at, LevelInv, Wide, nextKind, nextSize, suffix, stableTail, history_v, ...); see lin3i14_entry. *)
Class Far := far_ice : bool.
#[global] Instance far_plain : Far | 100 := false.
Section Far. Context {ic:Far}.
Definition right_at (bare:bool) q :=
 if bare then (if ic then lin3d25_train.trainR (lin3e51_wake.dts (S q)) (lin3e50_btrain.Db *> const s0) else frozen_tail q) else farS (FarO q).
Definition reserve_at (bare:bool) q := q - (if bare then 17 else 16).
Definition jump_at ka := jumpSize ka (throughD ka (depthD ka)).
End Far.

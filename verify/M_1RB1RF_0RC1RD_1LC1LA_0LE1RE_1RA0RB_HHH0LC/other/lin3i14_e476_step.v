From BusyCoq Require BB62 Helper.
From L3 Require lin3d25_train lin3e50_btrain lin3e51_wake.
From Coq Require Import List Arith ZArith NArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e96_ind.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Definition right_at (bare:bool) q :=
 if bare then lin3d25_train.trainR (lin3e51_wake.dts (S q)) (lin3e50_btrain.Db *> const s0)
 else farS (FarO q).

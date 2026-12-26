From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e41_fin lin3e640_stop lin3e93_sweep lin3i27_grow lin3i31_tower lin3i41_bridge.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e41_fin.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation risenOver := lin3i41_bridge.risenOver.
Local Notation farTen := lin3i41_bridge.farTen.
Local Notation atTen := lin3e640_stop.atTen.
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
Local Notation d2 := (lin3e41_fin.d3K (level 9) 21 21 0).
Local Notation ds := (dscG (level 9)).
Local Notation bT := (lin3i27_grow.baseT 9 d2 ds).
Local Notation lt13 := [(ds 3,bT 3,13*4^4-3);(ds 4,bT 4,13*4^3-3);(ds 5,bT 5,13*4^2-3);(ds 6,bT 6,13*4^1-3);(ds 7,bT 7,13*4^0-3)].
Local Notation qs13 := [1;1;1;2;0].
Definition far13 (kd:lin3e93_sweep.kd) (e1:nat) (R:list run) (v:nat) : Prop := farTen 9 7 kd e1 R v.
Definition zone13 (t w:list lev) : Prop := risenOver lt13 qs13 t w.
Definition top13 (v:nat) (w:list lev) : Prop := atTen (ds 8) (bT 8) 3 v w.

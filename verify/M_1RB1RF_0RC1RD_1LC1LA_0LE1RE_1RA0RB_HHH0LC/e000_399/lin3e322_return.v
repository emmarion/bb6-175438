From L3 Require lin3e257_measured lin3e259_block lin3e317_one lin3e319_cut.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e319_cut lin3e257_measured lin3e317_one lin3e259_block.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From Coq Require Import String.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Definition post196 := carry_top (lowD 5 3) stamp5 195 (currentR 5 8 195).
Local Opaque lin3e283_live.DatedInv currentR lin3e137_cnt.cntA lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e318_path.at_choice lin3e316_turn.changed lin3e316_place.place_guard.

From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e223_place.
Local Open Scope nat_scope.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_fin lin3e503_land lin3e503_direct.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition exact_high ka d :=
 full_land (upperP ka) (Z.to_N d) /\ merge_test (upperP ka) (D02K ka) d.

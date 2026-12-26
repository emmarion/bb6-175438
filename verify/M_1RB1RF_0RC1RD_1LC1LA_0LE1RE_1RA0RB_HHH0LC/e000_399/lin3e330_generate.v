From BusyCoq Require BB62.
From L3 Require lin3s10_core.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3b2_sim.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_full lin3e25_stop lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e213_pair lin3e220_choice.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition start_gap ka h f := N.of_nat (countM ka (h+2) (S (2+f))+3).
Definition start_runs ka h f w (R:list run) :=
 rle_cells (lin3s10_core.WOvC (sizeM ka)) ++
 (S0,N.of_nat (residueM ka (h+2) (2+S f) w))::R.
Lemma start_den ka h f w R :
 frozenM ka (h+2) (S f) w (den R 0inf) = den (start_runs ka h f w R) 0inf.
Proof.
 unfold start_runs,frozenM. rewrite WOvR_den. cbn [den]. rewrite Nat2N.id. reflexivity.
Qed.
Definition generated ka h f i t ms w R :=
 runsL ka (trlO ka i t (start_gap ka h f) [] ms) (start_runs ka h f w R).

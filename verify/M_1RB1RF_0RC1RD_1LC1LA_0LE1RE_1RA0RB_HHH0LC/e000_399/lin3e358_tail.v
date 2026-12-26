From Coq Require Import List Arith NArith ZArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e358_cover lin3e91_sweep.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma binary_price p c :
 (level_price-9*Z.of_nat (N.to_nat p)-5<=Z.of_N (aO 1 c) ->
  level_price-9*Z.of_N p-5<=Z.of_N (aO 1 c))%Z.
Proof. lia. Qed.

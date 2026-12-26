From L3 Require lin3e346_reset lin3e372_entry lin3e379_lift lin3e38_lvl lin3e392_lift lin3e401_six lin3e419_tune lin3e429_six_run lin3e469_paid lin3e469_same.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e372_entry lin3e379_lift lin3e392_lift lin3e401_six lin3e419_tune.
Import ListNotations.
From L3 Require Import lin3e38_lvl lin3e346_reset.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_scheme.rows_at lin3e390_depth.outputB lin3e227_relay.balanceAt lin3e316_place.behind lin3e41_tow.TInv lin3e283_scheme.scheduled lin3e285_index.payable_at.
From L3 Require Import lin3e469_same.
Local Open Scope nat_scope.
Local Opaque lin3e391_column.column_input lin3e391_top.top_input lin3e257_jump.jumpR Reserve.
From L3 Require Import lin3e469_paid.
Theorem margin592 a b :
 Reserve (PL 6 4) (date592 6 false (payTable 6 0) a b).
Proof.
 exact (earlier_reserve 2 remSix 0 _ _ _ ltac:(lia) initial_tests_six front_lifts_six
   lifts_at_six lin3e429_six_run.blank_loose_5116 a b).
Qed.

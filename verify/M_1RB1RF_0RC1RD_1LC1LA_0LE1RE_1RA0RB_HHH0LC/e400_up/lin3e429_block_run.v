From L3 Require lin3e372_entry lin3e379_lift lin3e392_lift lin3e401_six lin3e428_six_run lin3e429_block.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e372_entry lin3e379_lift lin3e401_six lin3e392_lift.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_scheme.scheduled lin3e390_depth.outputB lin3e283_scheme.rows_at lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e137_cnt.cntA.
Local Opaque remSix lin3e428_six.bounded_date.
From L3 Require Import lin3e429_block.
Theorem blank_capped_5116 : capped_request 2 remSix 0 5116 5100 1273.
Proof.
 exact (capped_block 2 remSix 0 _ _ _ ltac:(lia) initial_tests_six front_lifts_six lifts_at_six lin3e428_six_run.blank_bounded_3076).
Qed.

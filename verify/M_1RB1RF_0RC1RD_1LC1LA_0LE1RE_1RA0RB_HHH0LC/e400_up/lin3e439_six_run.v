From L3 Require lin3e372_entry lin3e379_lift lin3e392_lift lin3e401_six lin3e432_window lin3e435_six_run lin3e436_bill lin3e438_guard_run lin3e439_six.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e372_entry lin3e379_lift lin3e401_six lin3e392_lift lin3e432_window lin3e436_bill.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e374_dates.remB lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e41_tow.TInv lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e316_place.place_guard lin3e313_peel.next_cash.
Local Opaque lin3e390_depth.outputB lin3e283_test.canPay lin3e316_turn.changed lin3e317_one.carry_top.
Local Opaque remSix lin3e435_six.loose_limit.
From L3 Require Import lin3e439_six.
Theorem blank_6756 : post_middle 2 remSix 0 93 6756 6740 1683.
Proof.
 exact (middle_return 2 remSix 0 93 _ _ _ initial_tests_six front_lifts_six lifts_at_six
   (proj2 (window_5124 205) ltac:(lia)) due795 ltac:(lia) lin3e438_guard_run.place93 lin3e435_six_run.blank_6748).
Qed.

From L3 Require lin3e372_entry lin3e379_lift lin3e392_lift lin3e401_six lin3e432_window lin3e434_test lin3e435_six lin3e436_bill lin3e438_guard_run lin3e440_bill lin3e440_price lin3e454_limit lin3e454_loose_run.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e372_entry lin3e379_lift lin3e392_lift lin3e401_six lin3e432_window lin3e434_test lin3e435_six lin3e436_bill lin3e440_bill lin3e440_price.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e454_base.bottomSix.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e390_depth.outputB lin3e391_column.column_input lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR lin3e427_wide.past_short lin3e258_forecast.forecast lin3e299_pay.reset_rows.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e390_depth.outputB lin3e391_column.column_input lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR lin3e427_wide.past_short lin3e258_forecast.forecast lin3e299_pay.reset_rows.
Local Opaque remSix lin3e454_loose.at_ready_loose.
From L3 Require Import lin3e454_limit.
Theorem at_blank_date_5124 : at_fresh_loose 2 remSix 0 5124 5108 1275.
Proof.
 exact (at_date_four 2 remSix 0 _ _ _ ltac:(lia) initial_tests_six front_lifts_six lifts_at_six
   lin3e454_loose_run.at_blank_ready_5116).
Qed.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e390_depth.outputB lin3e391_column.column_input lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR lin3e427_wide.past_short lin3e258_forecast.forecast lin3e299_pay.reset_rows lin3e137_cnt.cntA.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e390_depth.outputB lin3e391_column.column_input lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR lin3e427_wide.past_short lin3e258_forecast.forecast lin3e299_pay.reset_rows lin3e137_cnt.cntA.
Local Opaque remSix lin3e454_limit.at_fresh_loose.
Theorem at_blank_6748 : at_loose_limit 2 remSix 0 203 6748 6732 1681.
Proof.
 exact (at_at_limit 2 remSix 0 _ _ _ 203 2 initial_tests_six front_lifts_six lifts_at_six
   (proj1 clocks592) (proj2 clocks592) six_prices (proj2 six_refusal) ltac:(lia)
   (proj2 (window_5124 205) ltac:(lia)) at_blank_date_5124).
Qed.
Local Opaque lin3e374_dates.remB lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e41_tow.TInv lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e316_place.place_guard lin3e313_peel.next_cash.
Local Opaque lin3e374_dates.remB lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e41_tow.TInv lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e316_place.place_guard lin3e313_peel.next_cash.
Local Opaque lin3e390_depth.outputB lin3e283_test.canPay lin3e316_turn.changed lin3e317_one.carry_top.
Local Opaque lin3e374_dates.remB lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e41_tow.TInv lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e316_place.place_guard lin3e313_peel.next_cash.
Local Opaque lin3e390_depth.outputB lin3e283_test.canPay lin3e316_turn.changed lin3e317_one.carry_top.
Local Opaque remSix lin3e454_limit.at_loose_limit.
Theorem at_blank_6756 : at_post_middle 2 remSix 0 93 6756 6740 1683.
Proof.
 exact (at_middle_return 2 remSix 0 93 _ _ _ initial_tests_six front_lifts_six lifts_at_six
   (proj2 (window_5124 205) ltac:(lia)) due795 ltac:(lia) lin3e438_guard_run.place93 at_blank_6748).
Qed.
Local Opaque lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e390_depth.outputB lin3e316_turn.changed lin3e317_one.carry_top lin3e283_test.canPay lin3e227_relay.balanceAt lin3e374_dates.remB.
Local Opaque lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e390_depth.outputB lin3e316_turn.changed lin3e317_one.carry_top lin3e283_test.canPay lin3e227_relay.balanceAt lin3e374_dates.remB.
Local Opaque remSix lin3e454_limit.at_post_middle.
Theorem at_blank_6780 : at_solo_stop 2 remSix 0 93 6780 6764 1689.
Proof.
 exact (at_single_run 2 remSix 0 93 _ _ _ space796 test796 due799 at_blank_6756).
Qed.
Local Opaque lin3e390_depth.outputB lin3e316_turn.changed lin3e374_dates.remB lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e300_plan.reset_top lin3e257_gate.scaleR lin3e313_peel.next_cash lin3e316_place.place_guard.
Local Opaque lin3e390_depth.outputB lin3e316_turn.changed lin3e374_dates.remB lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e300_plan.reset_top lin3e257_gate.scaleR lin3e313_peel.next_cash lin3e316_place.place_guard.
Local Opaque lin3e454_limit.at_solo_stop remSix.

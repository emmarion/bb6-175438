From L3 Require lin3e372_entry lin3e379_lift lin3e392_lift lin3e401_six lin3e424_lifts lin3e454_four_run lin3e454_loose.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e372_entry lin3e379_lift lin3e392_lift lin3e401_six lin3e424_lifts.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e454_base.bottomSix.
Local Opaque lin3e390_depth.outputB lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e391_column.column_input lin3e391_column.column_fits lin3e422_light.light_rows.
Local Opaque lin3e390_depth.outputB lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e391_column.column_input lin3e391_column.column_fits lin3e422_light.light_rows.
Local Opaque lin3e283_scheme.scheduled lin3e390_depth.outputB lin3e283_scheme.rows_at lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e137_cnt.cntA lin3e426_rows.installed_bare.
Local Opaque lin3e390_depth.outputB lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e391_column.column_input lin3e391_column.column_fits lin3e422_light.light_rows.
Local Opaque lin3e283_scheme.scheduled lin3e390_depth.outputB lin3e283_scheme.rows_at lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e137_cnt.cntA lin3e426_rows.installed_bare.
Local Opaque remSix lin3e454_four.at_four_stopped.
From L3 Require Import lin3e454_loose.
Theorem at_blank_bounded_3076 : at_bounded_date 2 remSix 0 3076 3060 763.
Proof.
 exact (at_bounded_four 2 remSix 0 _ _ _ ltac:(lia) initial_tests_six front_lifts_six lifts_at_six
    eq_refl (proj2 six_train) lin3e454_four_run.at_blank_stopped_3068).
Qed.
Local Opaque lin3e283_scheme.scheduled lin3e390_depth.outputB lin3e283_scheme.rows_at lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e137_cnt.cntA.
Local Opaque lin3e283_scheme.scheduled lin3e390_depth.outputB lin3e283_scheme.rows_at lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e137_cnt.cntA.
Local Opaque remSix lin3e454_loose.at_bounded_date.
Theorem at_blank_capped_5116 : at_capped_request 2 remSix 0 5116 5100 1273.
Proof.
 exact (at_capped_block 2 remSix 0 _ _ _ ltac:(lia) initial_tests_six front_lifts_six lifts_at_six at_blank_bounded_3076).
Qed.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e390_depth.outputB lin3e390_edge.at_request lin3e391_column.column_input lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR lin3e427_wide.past_short.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e390_depth.outputB lin3e390_edge.at_request lin3e391_column.column_input lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR lin3e427_wide.past_short.
Local Opaque remSix lin3e454_loose.at_capped_request.
Theorem at_blank_loose_5116 : at_loose_request 2 remSix 0 5116 5100 1273.
Proof.
 exact (at_assess_loose 2 remSix 0 _ _ _ ltac:(lia) initial_tests_six front_lifts_six lifts_at_six eq_refl (proj2 six_train) at_blank_capped_5116).
Qed.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e390_depth.outputB lin3e390_edge.at_request lin3e391_column.column_input lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR lin3e427_wide.past_short lin3e429_six.missing_reserve.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at lin3e390_depth.outputB lin3e390_edge.at_request lin3e391_column.column_input lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e257_jump.jumpR lin3e427_wide.past_short lin3e429_six.missing_reserve.
Local Opaque remSix lin3e454_loose.at_loose_request.
Theorem at_blank_ready_5116 : at_ready_loose 2 remSix 0 5116 5100 1273.
Proof.
 exact (at_ready_four 2 remSix 0 _ _ _ ltac:(lia) initial_tests_six front_lifts_six lifts_at_six
   fifth_digit at_blank_loose_5116).
Qed.

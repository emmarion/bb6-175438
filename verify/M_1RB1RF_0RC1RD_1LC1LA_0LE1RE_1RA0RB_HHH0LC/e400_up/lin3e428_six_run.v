From L3 Require lin3e372_entry lin3e379_lift lin3e392_lift lin3e401_six lin3e425_six_run lin3e428_six.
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
Local Opaque lin3e390_depth.outputB lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e391_column.column_input lin3e391_column.column_fits lin3e422_light.light_rows.
Local Opaque lin3e283_scheme.scheduled lin3e390_depth.outputB lin3e283_scheme.rows_at lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e137_cnt.cntA lin3e426_rows.installed_bare.
Local Opaque remSix lin3e425_six.four_stopped.
From L3 Require Import lin3e428_six.
Theorem blank_bounded_3076 : bounded_date 2 remSix 0 3076 3060 763.
Proof.
 exact (bounded_four 2 remSix 0 _ _ _ ltac:(lia) initial_tests_six front_lifts_six lifts_at_six
    eq_refl (proj2 six_train) lin3e425_six_run.blank_stopped_3068).
Qed.

From L3 Require lin3e372_entry lin3e379_lift lin3e392_lift lin3e395_entry lin3e400_six lin3e401_six lin3e408_chain lin3e408_date_run lin3e422_six.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e372_entry lin3e379_lift lin3e392_lift lin3e395_entry lin3e400_six lin3e401_six lin3e408_chain.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e390_depth.outputB lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e391_column.column_input lin3e391_column.column_fits lin3e422_light.light_rows.
Local Opaque lin3e390_depth.outputB lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e369_relay.RelayAt lin3e280_gap.rebuild lin3e409_rows.installed_train.
Local Opaque fundedEnd_tag shortPath_tag lin3e408_date.afterShort_tag lin3e422_six.priced_date remSix ceiling6.
From L3 Require Import lin3e422_six.
Theorem blank_priced112 : priced_date 2 remSix.
Proof.
 pose proof (from_funded_tag 2 0 _ _ ltac:(lia) eq_refl initial_tests_six front_lifts_six lifts_at_six lin3e408_date_run.blank_tag_516) as A.
 pose proof (pass_request_tag 2 0 _ _ _ _ _ initial_tests_six front_lifts_six A) as B.
 rewrite (proj1 six_train) in B.
 exact (price_date 2 0 remSix ceiling6 _ _ _ ltac:(lia) initial_tests_six front_lifts_six eq_refl (proj2 six_train) six_ceiling B).
Qed.

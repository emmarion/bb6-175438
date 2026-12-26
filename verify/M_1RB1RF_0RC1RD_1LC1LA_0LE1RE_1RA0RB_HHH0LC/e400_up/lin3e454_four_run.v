From L3 Require lin3e372_entry lin3e379_lift lin3e392_lift lin3e395_entry lin3e400_six lin3e401_six lin3e424_lifts lin3e454_four lin3e454_high lin3e454_high_run.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e372_entry lin3e379_lift lin3e392_lift lin3e395_entry lin3e400_six lin3e401_six lin3e424_lifts lin3e454_high.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e454_base.bottomSix.
From L3 Require Import lin3e454_four.
Theorem at_blank_priced112 : at_priced_date 2 remSix.
Proof.
 pose proof (at_from_funded_tag 2 0 _ _ ltac:(lia) eq_refl initial_tests_six front_lifts_six lifts_at_six lin3e454_high_run.at_blank_tag_516) as A.
 pose proof (at_pass_request_tag 2 0 _ _ _ _ _ initial_tests_six front_lifts_six A) as B.
 rewrite (proj1 six_train) in B.
 exact (at_price_date 2 0 remSix ceiling6 _ _ _ ltac:(lia) initial_tests_six front_lifts_six eq_refl (proj2 six_train) six_ceiling B).
Qed.
Theorem at_blank_funded_four : at_funded_four 2 remSix 0.
Proof.
 exact (at_fund_four 2 remSix 0 ltac:(lia) initial_tests_six front_lifts_six eq_refl
   (proj2 six_train) lifts_at_six at_blank_priced112).
Qed.
Theorem at_blank_short_3068 : at_four_short 2 remSix 0 3068 3052 761.
Proof.
 exact (at_short_block 2 remSix 0 ltac:(lia) initial_tests_six front_lifts_six lifts_at_six
   eq_refl (proj2 six_train) at_blank_funded_four).
Qed.
Theorem at_blank_stopped_3068 : at_four_stopped 2 remSix 0 3068 3052 761.
Proof.
 exact (at_step_four 2 remSix 0 _ _ _ ltac:(lia) initial_tests_six front_lifts_six lifts_at_six
   fifth_digit at_blank_short_3068).
Qed.

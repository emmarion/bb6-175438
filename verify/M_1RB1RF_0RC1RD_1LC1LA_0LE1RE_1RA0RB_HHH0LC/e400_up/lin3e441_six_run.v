From L3 Require lin3e372_entry lin3e379_lift lin3e392_lift lin3e401_six lin3e436_bill lin3e440_six_run lin3e441_six.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e372_entry lin3e379_lift lin3e401_six lin3e392_lift lin3e436_bill.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e258_forecast.forecast lin3e273_local.payable lin3e374_dates.remB lin3e317_one.carry_top lin3e257_gate.scaleR lin3e313_peel.next_cash lin3e257_jump.jumpR.
Local Opaque lin3e440_six.solo_stop remSix.
From L3 Require Import lin3e441_six.
Theorem blank_offer799 : second_offer 2.
Proof.
 exact (offer_from_stop 2 remSix 0 93 _ _ _ initial_tests_six front_lifts_six lifts_at_six
   room795 due795 lin3e440_six_run.blank_6780).
Qed.

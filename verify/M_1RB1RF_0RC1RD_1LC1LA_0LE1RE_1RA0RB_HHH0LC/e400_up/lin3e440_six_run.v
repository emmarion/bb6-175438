From L3 Require lin3e401_six lin3e439_six_run lin3e440_bill lin3e440_price lin3e440_six.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e401_six lin3e440_bill lin3e440_price.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e390_depth.outputB lin3e316_turn.changed lin3e317_one.carry_top lin3e283_test.canPay lin3e227_relay.balanceAt lin3e374_dates.remB.
Local Opaque remSix lin3e439_six.post_middle.
From L3 Require Import lin3e440_six.
Theorem blank_6780 : solo_stop 2 remSix 0 93 6780 6764 1689.
Proof.
 exact (single_run 2 remSix 0 93 _ _ _ space796 test796 due799 lin3e439_six_run.blank_6756).
Qed.

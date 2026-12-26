From L3 Require lin3e38_lvl lin3e401_six lin3e438_guard_run lin3e441_six_run lin3e442_return_run lin3e444_six lin3e454_limit_run lin3e465_back lin3e465_rate lin3e465_rate_run.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl lin3e401_six lin3e444_six.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e454_base.bottomSix.
From L3 Require Import lin3e465_rate lin3e38_lvl.
Local Open Scope nat_scope.
Local Opaque lin3e390_depth.outputB lin3e316_turn.changed lin3e374_dates.remB lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e443_wide.ready_prefix lin3e300_plan.reset_top lin3e257_gate.scaleR lin3e313_peel.next_cash lin3e316_place.place_guard.
Local Opaque lin3e454_limit.at_solo_stop remSix lin3e441_six.second_offer.
From L3 Require Import lin3e465_back.
Theorem blank800 : recorded800 2 remSix 0 93 19.
Proof.
 exact (record_visits 2 remSix 0 93 19 _ _ _
   (Nat.le_trans 1 976 _ ltac:(lia) (proj1 (regPL 6 2 ltac:(lia))))
   res_second lin3e465_rate_run.price93 lin3e465_rate_run.price19 ltac:(lia) lin3e438_guard_run.place93 lin3e441_six_run.blank_offer799
   ltac:(lia) lin3e442_return_run.place19 room799 lin3e454_limit_run.at_blank_6780).
Qed.

From BusyCoq Require Helper Individual62.
From L3 Require lin3b2_rle lin3c3_marker lin3e197_span lin3e25_body lin3e279_rows lin3e366_train lin3e93_sweep.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e279_rows lin3e25_body lin3e197_span lin3e366_train lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition height ds e p := S (p+S (sizeD (child_size ds) (e-2))).
Definition installed_train ds e p v R :=
 let h:=height ds e p in
 mk6 *> lin3e197_span.behind h 0 0inf=den R 0inf /\
 3<=v /\ (p4 (S h)<=Z.of_nat v-2)%Z.
Lemma finite_after h : Fin (mk6 *> lin3e197_span.behind h 0 0inf).
Proof.
 apply Fin_app. unfold lin3e197_span.behind. apply Fin_pow. apply Fin_trainR.
 apply Fin_app. apply Fin_pow. apply Fin_app. apply Fin_pow. exists (@nil run);reflexivity.
Qed.
Local Opaque lin3e230_cost.thirdGap lin3e276_trail.left_labels lin3e276_enter.measured_child lin3e258_forecast.forecast lin3e223_place.bigToken.

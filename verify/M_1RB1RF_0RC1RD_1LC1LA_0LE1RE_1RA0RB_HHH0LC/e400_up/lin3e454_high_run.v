From L3 Require lin3e25_body lin3e372_entry lin3e379_lift lin3e395_entry lin3e454_high lin3e454_short_run lin3e91_sweep lin3e96_ind.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e25_body lin3e395_entry.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e96_ind lin3e372_entry lin3e379_lift.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e454_base.bottomSix.
From L3 Require Import lin3e454_high.
Theorem at_blank_tag_516 :
 at_afterShort_tag 2 (farS (FarO (N.to_nat 16411559))) (ceiling6,1%Z) 516 500 123.
Proof.
 refine (at_short_return_tag 2 _ _ ltac:(lia) eq_refl _ initial_tests_six front_lifts_six lin3e454_short_run.at_supplied_tag_six).
 cbn [farS]. apply Fin_app. apply Fin_pow. exact (lin3e91_sweep.Fin_XO _).
Qed.

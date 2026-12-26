From L3 Require lin3e25_body lin3e372_entry lin3e379_lift lin3e395_entry lin3e408_date lin3e408_supply_run lin3e91_sweep lin3e96_ind.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e25_body lin3e372_entry lin3e96_ind lin3e379_lift.
Import ListNotations.
From L3 Require Import lin3e395_entry.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e255_run.path lin3e41_tow.TInv lin3e369_relay.RelayAt lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e243_affine.shift3.
Local Opaque lin3e386_fund.returnReserve lin3e408_start.shortEntry_tag lin3e408_date.afterShort_tag.
From L3 Require Import lin3e408_date.
Theorem blank_tag_516 :
 afterShort_tag 2 (farS (FarO (N.to_nat 16411559))) (ceiling6,1%Z) 516 500 123.
Proof.
 refine (short_return_tag 2 _ _ ltac:(lia) eq_refl _ initial_tests_six front_lifts_six lin3e408_supply_run.supplied_tag_six).
 cbn [farS]. apply Fin_app. apply Fin_pow. exact (lin3e91_sweep.Fin_XO _).
Qed.

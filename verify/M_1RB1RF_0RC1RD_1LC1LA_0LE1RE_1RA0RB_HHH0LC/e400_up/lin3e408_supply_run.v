From L3 Require lin3e221_loop lin3e25_body lin3e358_buffer lin3e370_both lin3e372_entry lin3e379_lift lin3e386_fund lin3e395_entry lin3e407_six lin3e408_start lin3e408_supply lin3e91_chain lin3e91_sweep lin3e96_ind.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e25_body lin3e372_entry lin3e370_both lin3e358_buffer lin3e96_ind lin3e91_chain lin3e379_lift.
Import ListNotations.
From L3 Require Import lin3e386_fund lin3e407_six lin3e408_start lin3e395_entry.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque returnReserve lin3e407_relay.firstRelay_tag shortEntry_tag lin3e93_sweep.p4 returnSize.
From L3 Require Import lin3e408_supply.
Theorem supplied_tag_six : shortEntry_tag 2 (farS (FarO (N.to_nat 16411559))) (ceiling6,1%Z) (returnReserve 2).
Proof.
 pose proof first_tag_six as R. unfold reserve6 in R.
 refine (supply_at_refusal_tag 2 _ _ _ ltac:(lia) eq_refl ltac:(unfold level;lia)
    initial_tests_six front_lifts_six
    (supply_tag 2 (Fb1R 3) _ (ceiling6,1%Z) (N.to_nat 16411559-16) ltac:(lia) eq_refl _
    initial_tests_six front_lifts_six (proj2 early_conditions) (far_room _ six_height) R)).
 cbn [farS]. apply Fin_app. apply Fin_pow. exact (lin3e91_sweep.Fin_XO _).
Qed.

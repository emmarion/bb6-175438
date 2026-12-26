From L3 Require lin3e221_loop lin3e25_body lin3e358_buffer lin3e370_both lin3e372_entry lin3e379_lift lin3e386_fund lin3e395_entry lin3e407_six lin3e454_early lin3e454_short lin3e91_chain lin3e91_sweep lin3e96_ind.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e221_loop lin3e25_body lin3e372_entry lin3e370_both lin3e358_buffer lin3e379_lift lin3e386_fund lin3e407_six lin3e395_entry lin3e91_chain lin3e96_ind.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e454_early.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Lres Fb1R.
Local Opaque lin3e454_base.bottomSix.
Local Opaque returnReserve lin3e407_relay.firstRelay_tag lin3e454_short.at_shortEntry_tag lin3e93_sweep.p4 returnSize.
From L3 Require Import lin3e454_short.
Theorem at_supplied_tag_six : at_shortEntry_tag 2 (farS (FarO (N.to_nat 16411559))) (ceiling6,1%Z) (returnReserve 2).
Proof.
 pose proof first_tag_six as R. unfold reserve6 in R.
 refine (at_supply_at_refusal_tag 2 _ _ _ ltac:(lia) eq_refl ltac:(unfold level;lia)
    initial_tests_six front_lifts_six
    (at_supply_tag 2 (Fb1R 3) _ (ceiling6,1%Z) (N.to_nat 16411559-16) bottom_is_six ltac:(lia) eq_refl _
    initial_tests_six front_lifts_six (proj2 early_conditions) (far_room _ six_height) R)).
 cbn [farS]. apply Fin_app. apply Fin_pow. exact (lin3e91_sweep.Fin_XO _).
Qed.

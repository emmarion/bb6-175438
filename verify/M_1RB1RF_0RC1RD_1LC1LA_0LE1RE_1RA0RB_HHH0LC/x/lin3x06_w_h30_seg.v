From L3 Require lin3h16_e511_scale lin3h17_limit lin3h22_values lin3h30_ladder.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3h16_e511_scale lin3h17_limit lin3h22_values lin3h30_ladder.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Lemma after_ladder ka : 7<=ka<=26 ->
 @ladder true ka 4 0 [@lin3h22_values.amountAt true ka 4;(4*@lin3h22_values.amountAt true ka 4-3*@lin3h22_values.amountAt true ka 3)%Z].
Proof.
 intros K.
 assert (S2:ka+7<=@lin3h16_e511_scale.spanT true 2) by (change (@lin3h16_e511_scale.spanT true 2) with 34;lia).
 split;[|split;[|exact I]].
 - unfold massAt. rewrite coef_zero.
   exact (@amount_value true ka 4 ltac:(lia) S2 (lin3h17_limit.origin_small ka (4*S (S 4)+3) ltac:(lia) ltac:(lia))).
 - unfold massAt. rewrite (coef_next 3 0 ltac:(lia)),!coef_zero.
   exact (@mixed_value true ka 3 ltac:(lia) S2 (lin3h17_limit.origin_small ka (4*S (S (S 3))+3) ltac:(lia) ltac:(lia))).
Qed.

From L3 Require lin3e221_loop lin3e41_fin lin3e514_deficit lin3ex6u_c_h22_values lin3h17_limit lin3h22_values lin3h30_ladder lin3x03_pay lin3x15_pay.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3h17_limit lin3h22_values lin3h30_ladder.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Notation ka9 := (level 5).
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation am u := (@lin3h22_values.amountAt true (level 5) u).
Local Notation d9 := (lin3e41_fin.d3K (level 5) 0 0 0).
Local Notation matureLine := lin3x03_pay.anyLevel.
Lemma after_ladder ka : 7<=ka<=ka ->
 @ladder true ka 4 0 [@lin3h22_values.amountAt true ka 4;(4*@lin3h22_values.amountAt true ka 4-3*@lin3h22_values.amountAt true ka 3)%Z].
Proof.
 intros K.
 assert (S2:lin3x15_pay.anyDate ka 2) by (exact I).
 split;[|split;[|exact I]].
 - unfold massAt. rewrite coef_zero.
   exact (@lin3ex6u_c_h22_values.amount_value true ka 4 ltac:(lia) S2 (lin3h17_limit.origin_small ka (4*S (S 4)+3) ltac:(lia) ltac:(lia))).
 - unfold massAt. rewrite (coef_next 3 0 ltac:(lia)),!coef_zero.
   exact (@lin3ex6u_c_h22_values.mixed_value true ka 3 ltac:(lia) S2 (lin3h17_limit.origin_small ka (4*S (S (S 3))+3) ltac:(lia) ltac:(lia))).
Qed.

From L3 Require lin3e223_place lin3e525_tick lin3h15_e504_class lin3h15_e504_hist lin3h15_e505_pay lin3h16_e507_seq lin3h16_e512_turn lin3h18_touch.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3h15_e504_hist.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3h15_e505_pay lin3h16_e512_turn lin3h18_touch.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Lemma root_amount ka D G : 6<=ka ->
 further (upperP ka) (lastPaid (upperP ka) (@lin3h15_e504_hist.due true ka (2*D+3)) (@lin3h15_e504_class.writes true ka (2*D+3) (S (S D))))
   (@lin3h16_e507_seq.fee true ka D) (@lin3h16_e512_turn.far true ka D G)=callAmount ka D G.
Proof.
 intro K. unfold lin3e525_tick.lastPaid,callAmount.
 rewrite (@lin3h15_e505_pay.last_out true ka (2*D+3) (S (S D)) K ltac:(lia)). reflexivity.
Qed.

(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import e184_to_e227_upper e227_to_e335_child e239_to_e506_start e246_to_h10_exit e499_to_e512_hit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3h18_touch.
Import Znumtheory Zpow_facts lin3e223_place lin3h16_e512_turn lin3h15_e505_pay lin3h16_e507_seq lin3e525_tick.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Definition callAmount ka d (G:N) : Z :=
 further (upperP ka) (@lin3h15_e505_pay.exitPay true ka (2*d+3) (S (S d))) (@lin3h16_e507_seq.fee true ka d)
   (@lin3h16_e512_turn.far true ka d G).
End lin3h18_touch.

Module lin3h32_touch.
Import Znumtheory Zpow_facts lin3e223_place lin3h15_e504_hist lin3e525_tick lin3h15_e505_pay lin3h16_e512_turn lin3h18_touch.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Lemma root_amount ka D G : 6<=ka ->
 further (upperP ka) (lastPaid (upperP ka) (@lin3h15_e504_hist.due true ka (2*D+3)) (@lin3h15_e504_class.writes true ka (2*D+3) (S (S D))))
   (@lin3h16_e507_seq.fee true ka D) (@lin3h16_e512_turn.far true ka D G)=callAmount ka D G.
Proof.
 intro K. unfold lin3e525_tick.lastPaid,callAmount.
 rewrite (@lin3h15_e505_pay.last_out true ka (2*D+3) (S (S D)) K ltac:(lia)). reflexivity.
Qed.
End lin3h32_touch.

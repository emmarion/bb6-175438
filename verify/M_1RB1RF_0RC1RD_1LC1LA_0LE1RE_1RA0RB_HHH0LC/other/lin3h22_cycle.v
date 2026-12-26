From L3 Require lin3h17_e512_turn lin3h18_touch lin3h20_cycle lin3h22_values.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3h17_e512_turn lin3h18_touch lin3h20_cycle.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Lemma amount_call_at ka u :
 callAmount ka (2*S u+2) (@lin3h17_e512_turn.refund true ka (2*u+2))=@lin3h22_values.amountAt true ka u.
Proof. rewrite call_amount. unfold lin3h22_values.amountAt. reflexivity. Qed.

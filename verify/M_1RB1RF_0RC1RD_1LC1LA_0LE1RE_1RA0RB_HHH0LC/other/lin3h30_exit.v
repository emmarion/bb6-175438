From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e227_relay lin3h15_e504_hist lin3h15_e525_plan.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Lemma due_form ka Q : @lin3h15_e504_hist.due true ka Q = balanceAt ka (17+8*Q) (2+2*Q).
Proof. rewrite (@lin3h15_e525_plan.amount_at true ka Q). reflexivity. Qed.

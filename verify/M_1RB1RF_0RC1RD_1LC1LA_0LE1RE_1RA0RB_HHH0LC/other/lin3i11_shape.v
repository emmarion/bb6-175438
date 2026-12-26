From L3 Require lin3e227_upper lin3e41_tow lin3e570_row lin3e729_caller lin3e766_roll lin3e766_view lin3f27_link.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e570_row.
Import ListNotations.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e696_law.rootCase.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e696_law.rootCase.
Lemma retry_cut d r u T :
 lin3e766_view.retryRow d r u u T=lin3f27_link.rowRuns d r u u (lin3e729_caller.returnFields d r u) T.
Proof.
 unfold lin3e766_view.retryRow,lin3e766_roll.returnedRuns. cbv zeta. rewrite Nat.ltb_irrefl. reflexivity.
Qed.
Lemma retry_paid d r u m T :
 (lin3e227_upper.tollL (dP d)<=lin3e570_row.rowPrice d r u)%Z ->
 lin3e766_view.retryRow d r u m T=lin3f27_link.rowRuns d r u m (lin3e729_caller.returnFields d r u) T.
Proof.
 intro H. unfold lin3e766_view.retryRow,lin3e766_roll.returnedRuns. cbv zeta.
 replace (lin3e570_row.rowPrice d r u <? lin3e227_upper.tollL (dP d))%Z with false by (symmetry;apply Z.ltb_ge;exact H).
 rewrite Bool.andb_false_r. reflexivity.
Qed.

From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e280_gap lin3e281_clear.
Local Open Scope nat_scope.
Lemma cleared_runs ds ss r a R P :
 runsZ P (zoneT ds (cleared ds ss r a) []) R=rebuild ds ss r a R.
Proof.
 revert ss r P. induction ds as [|d t IH];intros [|s u] r P;try reflexivity.
 cbn [cleared zoneT rebuild].
 cbn [empty_row lvOf runsZ runsA runsB].
 rewrite IH. reflexivity.
Qed.

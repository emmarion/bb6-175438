From BusyCoq Require Helper.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d25_train lin3e51_wake.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3i14_e626_kind lin3e203_train lin3e201_wake lin3d28_dd lin3e197_span lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma death_markers p :
 suffix DeathTrain p=trainR (dts (S (S p))) (Dd *> 0inf).
Proof.
 unfold suffix,lin3e197_span.behind.
 replace (S (S p)-1) with (S p) by lia.
 fold (back1 (S p) 0 0inf). rewrite train_id by lia. rewrite dts_dtsN. reflexivity.
Qed.

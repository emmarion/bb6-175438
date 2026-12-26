From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e27_geo.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Lemma vL_inj l k v w : 2<=l -> vL l k v=vL l k w -> v=w.
Proof. unfold vL. intros L E. assert (X:(l-1)*(v-w)=0) by lia. apply Z.mul_eq_0 in X. lia. Qed.

From L3 Require lin3e20_zone lin3e223_place lin3e35_kap.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e223_place.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma up_eq k : lin3e223_place.upperP k=8*P0K k+16.
Proof. unfold lin3e223_place.upperP,Pnx,PK. lia. Qed.

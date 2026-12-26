From L3 Require lin3e549_bounds lin3e599_lift.
From Coq Require Import Arith Lia ZArith List NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e549_bounds lin3e599_lift.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP lin3e473_tower.height7.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e582_path.shortPath.
Local Open Scope nat_scope.
Local Opaque lin3e366_train.valueD lin3e366_train.sizeD.
Local Open Scope nat_scope.
Definition returnDate depth q := callDate (Nat.iter depth parentDate q).

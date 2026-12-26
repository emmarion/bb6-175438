From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e259_index lin3e35_kap lin3e472_room lin3e697_seven lin3e715_law lin3e719_back lin3e719_room.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e259_index.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e221_loop lin3e472_room lin3e697_seven lin3e715_law lin3e719_back lin3e719_room.
Local Open Scope nat_scope.
Local Opaque lin3e715_walk.joinedSize.
Local Open Scope nat_scope.
Lemma wide_seven : wideRoom 7 3484.
Proof. unfold wideRoom. rewrite (proj1 root_seven). split;apply Nat.leb_le;vm_compute;reflexivity. Qed.
Lemma root_size_seven :
 Z.of_nat (afterRootSize 3 3484)=532844078%Z.
Proof.
 unfold afterRootSize,countTurns. change (level 3) with 7. rewrite (proj1 root_seven).
 replace (S (3484-3391)) with 94 by (vm_compute;reflexivity). replace (markerAt 2 3391) with 1696 by (vm_compute;reflexivity).
 pose proof joined_seven. pose proof seven_level. unfold upperP,Pnx,PK. lia.
Qed.

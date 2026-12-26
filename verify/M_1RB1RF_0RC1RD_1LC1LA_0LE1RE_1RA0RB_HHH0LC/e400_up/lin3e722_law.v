From BusyCoq Require TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e472_room lin3e548_cut lin3e668_law lin3e702_case lin3e718_object lin3e719_back lin3e719_law lin3e719_room lin3e720_law lin3e720_second lin3e722_place lin3e722_read lin3e722_room lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e35_kap lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e718_object lin3e548_cut lin3e702_case.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e668_law lin3e720_law.
Local Open Scope nat_scope.
Local Opaque lin3e505_pay.exitPay finalCall.
Local Open Scope Z_scope.
Local Opaque lin3e93_sweep.p4.
From L3 Require Import lin3e722_room lin3e722_place lin3e719_room lin3e719_back lin3e720_second.
Local Open Scope nat_scope.
Local Opaque placed merged afterRootSize.
From L3 Require Import lin3e221_loop lin3e472_room lin3e719_law lin3e722_read.
Local Open Scope nat_scope.
Definition slotSize n q := afterRootSize n q+upperP (level n)+4.
Definition frozenRear k C B :=
 runsB (upperP k) (Some (merged k (S (finalCall C)))) (secondTail k C B).
Theorem advance_slots n q C c B :
 let k:=level n in
 7<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=3 ->
 lowerBand k q -> wideRoom k q ->
 reading (S n) (upperP k) (afterRootSize n q) (bothRear k C B) c ->
 exists dst,c -[tm]->* dst /\ atFrozen (S n) (upperP k) (slotSize n q) (frozenRear k C B) dst.
Proof.
 intros k K F L H A J Read.
 exact (read_fee (S n) _ _ _ (frozenRear k C B) c
   (slot_space n q K A J) (placement k C K F L H) Read).
Qed.
Lemma size_slot_seven : Z.of_nat (slotSize 3 3484)=533848954%Z.
Proof.
 unfold slotSize. change (level 3) with 7. unfold upperP,Pnx,PK.
 pose proof root_size_seven. pose proof seven_level. lia.
Qed.

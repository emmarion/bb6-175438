From L3 Require lin3e41_tow lin3e570_row lin3e573_order lin3e627_cost lin3e647_price.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn lin3e636_ports.visits.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e636_ports.visits lin3e584_row.profile.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shifted lin3e635_stream.beside.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize.
From L3 Require Import lin3e647_price lin3e573_order.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e647_cut.capped rowPrice capital lin3e584_row.profile.
From L3 Require Import lin3e627_cost.
Local Open Scope nat_scope.
Local Transparent rowFund lin3e647_cut.capped rowPrice capital lin3e617_path.clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e584_row.profile lin3e584_plan.amount rowIn lin3e437_six.secondD.
From L3 Require Import lin3e647_price.
Local Open Scope nat_scope.
Local Opaque rowPrice lin3e550_first.firstPrice lin3e565_tail.thirdLength.
Local Open Scope nat_scope.
Local Opaque rowFund lin3e647_cut.capped firstLoss lin3e632_row.exactRow.
Fixpoint boundary_at (ok:nat->bool) (m:nat) :=
 match m with 0=>0 | S j=>let i:=boundary_at ok j in if ok i then S i else i end.
Lemma boundary_spec ok m :
 let u:=boundary_at ok m in u<=m /\ (u=m \/ ok u=false) /\
 forall i,i<u -> ok i=true.
Proof.
 induction m as [|m IH];[cbn;split;[lia|split;[left;reflexivity|intros;lia]]|].
 cbn [boundary_at]. destruct IH as (L & E & H).
 destruct (ok (boundary_at ok m)) eqn:G.
 - split;[lia|]. split;[destruct E;[left;lia|discriminate]|].
   intros i I. destruct (Nat.eq_dec i (boundary_at ok m)) as [->|N];[exact G|apply H;lia].
 - split;[lia|]. exact (conj (or_intror G) H).
Qed.
Definition limitAt d r := boundary_at (fun i=>(rowPrice d r i<=?dM d)%Z).
Definition lostAt d r u :=
 boundary_at (fun i=>(valueAt d r u i<=?dM d)%Z) (u/2).
Lemma limit_spec d r m : priceStop d r m (limitAt d r m).
Proof.
 unfold limitAt. destruct (boundary_spec (fun i=>(rowPrice d r i<=?dM d)%Z) m) as (L & E & H).
 split;[exact L|]. split.
 - destruct E as [E|E];[left;exact E|right;apply Z.leb_gt;exact E].
 - intros i I. apply Z.leb_le,H,I.
Qed.
Lemma limit_eq d r m u : priceStop d r m u -> limitAt d r m=u.
Proof.
 intro U. destruct (price_stop d r m) as (w & _ & W).
 exact (eq_trans (eq_sym (W _ (limit_spec _ _ _))) (W _ U)).
Qed.
Lemma lost_eq d r u j : firstLoss d r u j -> lostAt d r u=j.
Proof.
 intros ((J & G & F) & _).
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?dM d)%Z) (u/2)) as (L & E & H).
 fold (lostAt d r u) in L,E,H.
 destruct (Nat.lt_trichotomy (lostAt d r u) j) as [T|[T|T]];[|exact T|].
 - destruct E as [E|E];[lia|]. apply Z.leb_gt in E. pose proof (F _ T). lia.
 - pose proof (H j T) as U. apply Z.leb_le in U. lia.
Qed.

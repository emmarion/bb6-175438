From BusyCoq Require TM.
From L3 Require lin3e41_tow lin3e569_track lin3e570_row lin3e627_cost lin3e632_row lin3e636_cut lin3e636_ports lin3e91_chain lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e91_chain.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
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
From L3 Require Import lin3e636_ports.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e91_chain.
Local Open Scope nat_scope.
Local Opaque lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand shifted shiftedDate.
Local Open Scope nat_scope.
Local Transparent shiftedDate.
From L3 Require Import lin3e569_track.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e583_four.initialBill.
From L3 Require Import lin3e636_ports.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn visits.
From L3 Require Import lin3e636_cut lin3e632_row lin3e627_cost.
Local Open Scope nat_scope.
Local Transparent visits shifted lin3e635_stream.beside.
Local Opaque present rowFund lin3e583_pass.routeActions exactRow.
Definition cutAt n R dst :=
 exists D Q d r u j G a b t,
 failsPrice d r u /\ landsUntil d r u /\ firstLoss d r u j /\
 exactRow n (Fb1R (S n)) Q (S D) d r u j G a b t R dst.
Definition stops n d r m (A:visitState) :=
 forall R z c, A R m z c -> present d r m z ->
 exists dst,c -[tm]->+ dst /\ cutAt n R dst.
Definition capped n D Q d r m A :=
 visits n (S D) Q (dP d) (rowIn d r) m A /\ stops n d r m A.
Lemma visit_le n D Q P g m A u :
 u<=m -> visits n D Q P g m A -> visits n D Q P g u A.
Proof.
 intros L (F & S0 & T & E).
 split;[intros R j t c q a p w H;exact (F R j t c q a p w ltac:(lia))|].
 split;[intros R j t c w C h s p q H;exact (S0 R j t c w C h s p ltac:(lia))|].
 split;[intros R j t c w C y v s p q H;exact (T R j t c w C y v s p ltac:(lia))|].
 intros R j t c H. exact (E R j t c ltac:(lia)).
Qed.
Local Transparent present.
Theorem first_cut n D Q d r m A u :
 visits n (S D) Q (dP d) (rowIn d r) m A -> u<m ->
 failsPrice d r u -> landsUntil d r u -> capped n D Q d r u A.
Proof.
 intros V H F L. split;[exact (visit_le _ _ _ _ _ _ _ _ ltac:(exact (Nat.lt_le_incl _ _ H)) V)|].
 intros R z c C [P _].
 destruct (ledger_shape _ _ _ _ _ _ P) as (G & a & b & t & E & _). subst z.
 destruct (visit_cutoff n D Q A m d r u G a b t R c V H C F L)
   as (j & (J & dst & Run & End) & _).
 exists dst. split;[exact Run|].
 exists D,(Q u),d,r,u. exists j,G,a,b,t. exact (conj F (conj L (conj J End))).
Qed.

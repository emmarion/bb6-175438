From L3 Require lin3e257_budget lin3e257_forget lin3e41_tow lin3e525_tick lin3e551_read lin3e570_quiet lin3e570_row lin3e582_flow lin3e583_pass lin3e640_quiet.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e582_flow.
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
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows.
From L3 Require Import lin3e570_row lin3e525_tick lin3e583_pass.
Local Open Scope nat_scope.
Local Opaque lin3e540_touch.atDate lin3e525_bridge.freeAt rowIn.
From L3 Require Import lin3e570_quiet.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e551_read lin3e257_forget lin3e257_budget.
Local Open Scope nat_scope.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ.
Local Open Scope nat_scope.
Local Opaque rowFund rowPrice lin3e573_order.capital.
Local Open Scope nat_scope.
Local Transparent rowFund rowPrice lin3e573_order.capital.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue.
Local Open Scope nat_scope.
Local Opaque rowFund rowIn lin3e437_six.secondD.
Local Open Scope nat_scope.
Local Opaque rowPrice lin3e550_first.firstPrice lin3e565_tail.thirdLength.
Local Open Scope nat_scope.
Local Opaque rowFund.
From L3 Require Import lin3e640_quiet.
Local Open Scope nat_scope.
Local Transparent present.
Local Open Scope nat_scope.
Local Opaque present.
Local Open Scope nat_scope.
Local Opaque rowPrice rowFund lin3e550_first.firstPrice rowIn present.
Local Open Scope nat_scope.
Local Opaque present.
From L3 Require Import lin3e257_budget lin3e257_forget lin3e570_quiet lin3e640_quiet.
Local Open Scope nat_scope.
Fixpoint advanceFields d r h n v :=
 match n with
 | 0=>v
 | S a=>advanceFields d r (S h) a (localNext d (rowIn d r h) v)
 end.
Lemma quiet_exact d r h n z :
 (forall i,h<=i<h+n -> rowFund d r i) ->
 present d r h z -> phaseR (visible z)+n<=3 ->
 exists w,routeActions (dP d) (rowIn d r) h n false 0 z false 0 w /\
 present d r (h+n) w /\ List.tl w=List.tl z /\ visible w=advanceFields d r h n (visible z).
Proof.
 revert h z. induction n as [|n IH];intros h z F P L.
 - exists z. rewrite !Nat.add_0_r. split;[repeat split|exact (conj P (conj eq_refl eq_refl))].
 - destruct (row_quiet d r h z (F h ltac:(lia)) P ltac:(lia))
     as (a & V & T & E & U).
   pose proof (phase_inc d (rowIn d r h) (visible z) ltac:(lia)) as Y. rewrite <-U in Y.
   destruct (IH (S h) a (fun i I=>F i ltac:(lia)) T ltac:(lia)) as (w & Path & End & G & Z0).
   exists w. split.
   + exists false,0,a. exact (conj (ascendAt _ _ _ _ _ _ (rise_sound _ _ _ _ V)) Path).
   + replace (h+S n) with (S h+n) by lia. split;[exact End|]. split;[exact (eq_trans G E)|]. rewrite Z0,U. reflexivity.
Qed.

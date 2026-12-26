From BusyCoq Require Individual62.
From L3 Require lin3e221_loop lin3e41_tow lin3e437_six lin3e549_bounds lin3e550_first lin3e554_source lin3e569_track lin3e570_row lin3e595_calls lin3e617_path lin3e627_arrive lin3e627_cost lin3e627_root lin3e627_scan lin3e632_row lin3e636_base lin3e647_cut lin3e650_second lin3e91_chain.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e549_bounds lin3e617_path lin3e91_chain.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e595_calls lin3e550_first.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3e627_arrive.
Local Open Scope nat_scope.
Local Opaque clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e91_chain.
Local Open Scope nat_scope.
Local Opaque lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
From L3 Require Import lin3e569_track lin3e636_base.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn lin3e636_ports.visits clockState.
From L3 Require Import lin3e550_first.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize lin3e636_ports.visits lin3e584_row.profile.
Local Open Scope nat_scope.
Local Transparent clockState lin3e636_ports.shifted lin3e635_stream.beside.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize.
From L3 Require Import lin3e647_cut.
Local Open Scope nat_scope.
Local Opaque rowFund capped rowPrice lin3e573_order.capital lin3e584_row.profile.
From L3 Require Import lin3e627_scan lin3e627_cost lin3e627_root lin3e437_six lin3e554_source lin3e550_first lin3e595_calls lin3e636_base.
Local Open Scope nat_scope.
Local Transparent rowFund capped rowPrice lin3e573_order.capital clockAt.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue initialUpper lin3e554_guard.upperValue.
From L3 Require Import lin3e650_second lin3e632_row.
Local Open Scope nat_scope.
Local Transparent present.
Local Opaque rowIn rowList secondD firstPrice.
Lemma no_caller P f z C g j t :
 callers [] P f z C g j t -> z=t.
Proof. intro H. inversion H. reflexivity. Qed.
Definition callerState n D d r := clockState n D (dP d) (rowIn d r).
Definition hasLimit n D d r m :=
 capped n (length D) (visitDate D) d r m (callerState n D d r).
Theorem root_limit n x :
 let k:=level n in
 7<=k -> firstPrice k x -> hasLimit n [] (secondD k) (initialUpper k) x.
Proof.
 intros k K X. split;[exact (clock_visits n [] _ _ x x K X (le_n _) I)|].
 intros R w c (s & Head & C & Free) [P _].
 pose proof (no_caller _ _ _ _ _ _ _ C) as Eq.
 destruct (ledger_shape _ _ _ _ _ _ P) as (G & a & b & t & E & _). rewrite E in Eq.
 destruct (second_loss k x K X) as [F L].
 destruct (row_loss _ _ _ F L) as (j & J & _).
 pose proof (transfer_root k x s 0 _ _ _ K Head
   (lin3e595_calls.regular_limit k x _ K X (le_n _)) (here _ _ _)) as H.
 rewrite Eq in H.
 rewrite <-(second_input k) in H.
 destruct (depth_cut n (Fb1R (S n)) (callDate x) 0 (secondD k) (initialUpper k) x j G a b t R s c H J Free)
    as (hit & Path & Out).
 destruct (full_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ F J Out) as (dst & Move & End).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Path Move)|].
 exists 0,(callDate x),(secondD k),(initialUpper k),x. exists j,G,a,b,t.
 exact (conj F (conj L (conj J End))).
Qed.

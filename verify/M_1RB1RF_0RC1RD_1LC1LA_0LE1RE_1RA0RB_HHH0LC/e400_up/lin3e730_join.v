From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e671_law lin3e695_bridge lin3e702_case lin3e705_end lin3e719_back lin3e720_second lin3e722_law lin3e724_law lin3e725_law lin3e727_after lin3e727_object lin3e728_guard lin3e729_inner lin3e730_fixed lin3e730_pass lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e223_place lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e702_case.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e505_pay.exitPay lin3e668_law.finalCall.
From L3 Require Import lin3e720_second.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e221_loop lin3e719_back lin3e722_law lin3e724_law.
Local Open Scope nat_scope.
Local Opaque twoSize.
From L3 Require Import lin3e695_bridge lin3e705_end.
Local Open Scope nat_scope.
Local Opaque lin3e716_iter.rearAfter.
From L3 Require Import lin3e725_law lin3e727_object lin3e727_after lin3e728_guard lin3e729_inner lin3e705_end lin3e730_pass lin3e730_fixed.
Local Open Scope nat_scope.
Local Opaque rowBase.
Theorem through_second n R c q :
 let k:=level n in let C:=rootDate k in let B:=rowBase k R in
 7<=k -> beforeTwo n R c -> firstEdge k -> lowerBand k q -> wideRoom k q ->
 Nat.even (S n)=true -> leftCount (S n)=1 -> 12<=C -> C mod 4=3 -> endsFit k C ->
 exists dst,c -[tm]->+ dst /\ startTwo k B /\
 scanning (S n) 10 false (Pnx (upperP k)) (afterTwo n q C) B dst.
Proof.
 intros k C B K Entry [_ Test] H J V L D E Fit.
 pose proof (root_date k K) as F.
 destruct (second_base n C R c K F Entry Test) as (v & Run & First).
 assert (Base:startTwo k B).
 { destruct First as (T & w & _ & U & _). exact U. }
 destruct (base_cycle n q v B K H J V L D E First) as (y & Turn & Slots).
 destruct (advance_slots n q C y B K F D E H J Slots) as (z & A & Frozen).
 destruct (second_arrival n q C B z K F D E H J Frozen) as (a & Y & Next).
 destruct (expose_turns n q C B a K eq_refl H J Next) as (b & X & Old).
 destruct (sweep_second n q C B b K eq_refl H J (two_ends k C K F Fit) Old)
    as (dst & P & End).
 exists dst. split;[|exact (conj Base End)].
 exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run Turn)
    (evstep_trans _ _ _ _ A (evstep_trans _ _ _ _ Y (evstep_trans _ _ _ _ X P)))).
Qed.

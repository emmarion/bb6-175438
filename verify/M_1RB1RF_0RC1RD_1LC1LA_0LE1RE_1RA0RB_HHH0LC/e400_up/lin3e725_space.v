From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e437_six lin3e548_cut lin3e549_bounds lin3e554_source lin3e653_start lin3e659_bound lin3e664_prefix lin3e668_law lin3e671_law lin3e699_bound lin3e699_pin lin3e702_case lin3e714_train lin3e719_back lin3e722_law lin3e722_room lin3e724_law lin3e725_tag.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e223_place lin3e659_bound lin3e664_prefix lin3e671_law lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e548_cut lin3e702_case.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e505_pay.exitPay finalCall.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper.
From L3 Require Import lin3e221_loop lin3e549_bounds lin3e699_pin lin3e699_bound lin3e719_back lin3e722_room lin3e722_law lin3e724_law lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque twoSize.
Lemma budget_next P y t m :
 128<=P -> y<=limit P+3+PEof P -> t<=P -> m<=P ->
 y+t*(Pnx P+3)+m+Pnx P+5<=limit (Pnx P).
Proof.
 intros L Y T M. pose proof (Nat.mul_le_mono_r _ _ (Pnx P+3) T).
 unfold limit,PEof,Pnx in *. rewrite Nat.pow_2_r in Y|-*. nia.
Qed.
Definition secondMarker k C := wideMarker (secondD k) (initialUpper k) (finalCall C).
Definition secondSize n q C := twoSize n q+secondMarker (level n) C.
Definition secondTurns k C := S (finalCall C-horizonX k).
Local Transparent twoSize.
Theorem budget_two n q C :
 let k:=level n in let P:=Pnx (upperP k) in
 7<=k -> lowerBand k q -> wideRoom k q -> lin3e548_cut.firstOver k C ->
 C=rootDate k ->
 128<=P /\ 64<=twoSize n q /\
 secondSize n q C+secondTurns k C*(P+3)+horizonX k/2+P+5<=limit P.
Proof.
 intros k P K A J F Eq.
 destruct (slot_space n q K A J) as (L & Q & _ & Cap). fold k in L,Q,Cap.
 pose proof (fourth_date k q K (lower_multiplier _ _ A)) as E.
 destruct (turn_spec k K) as (Low & _ & B).
 pose proof (charge_late k _ (B (q-1) ltac:(lia))) as U.
 pose proof (proj1 (final_bounds k C K F)) as Bound.
 assert (J0:C<=q) by (rewrite Eq;exact (proj1 J)).
 assert (N:C<=upperP k) by (unfold upperP,Pnx,PK;lia).
 pose proof (proj1 (usable _ _ (finalCall C) (proj1 (plain_second k K)))) as M.
 fold (secondMarker k C) in M.
 pose proof (Nat.Div0.mul_div_le (finalCall C) 2).
 pose proof (Nat.Div0.mul_div_le (horizonX k) 2).
 assert (R:finalCall C<C).
 { pose proof (proj1 (proj2 (final_bounds k C K F))) as W. unfold callDate in W. lia. }
 assert (Y:twoSize n q<=limit (upperP k)+3+PEof (upperP k)).
 { unfold twoSize,slotSize. fold k. lia. }
 split;[unfold P,Pnx;lia|]. split;[unfold twoSize,slotSize;fold k;lia|].
 pose proof (budget_next _ _ (secondTurns k C) (secondMarker k C+horizonX k/2) L Y
    ltac:(unfold secondTurns;lia) ltac:(unfold secondMarker in *;lia)) as V.
 unfold secondSize. fold k P in V|-*. lia.
Qed.

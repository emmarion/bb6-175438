From BusyCoq Require TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e437_six lin3e554_source lin3e594_prefix lin3e653_start lin3e668_law lin3e671_law lin3e702_case lin3e714_train lin3e716_iter lin3e719_back lin3e723_law lin3e724_law lin3e725_prefix lin3e725_space lin3e725_tag lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e223_place lin3e671_law lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e594_prefix lin3e716_iter lin3e702_case.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e505_pay.exitPay finalCall.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper.
From L3 Require Import lin3e221_loop lin3e719_back lin3e723_law lin3e724_law lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque twoSize.
From L3 Require Import lin3e725_space lin3e725_prefix.
Local Open Scope nat_scope.
Local Opaque rearAfter.
Definition olderTwo k C B :=
 let x:=horizonX k in rearAfter (secondD k) (initialUpper k) x (x/2) (secondTurns k C) B.
Definition beforeTurns n q C B dst :=
 let k:=level n in pastFrozen (S n) (upperP k) (secondSize n q C) 3 (olderTwo k C B) dst.
Theorem expose_turns n q C B c :
 let k:=level n in
 7<=k -> C=rootDate k -> lowerBand k q -> wideRoom k q ->
 atSecond n q C B c ->
 exists dst,c -[tm]->* dst /\ beforeTurns n q C B dst.
Proof.
 intros k K D H J A.
 pose proof (root_date k K) as F. rewrite <-D in F.
 destruct (budget_two n q C K H J F D) as (L & V & U).
 destruct (emitted_tags _ _ (finalCall C) (plain_second k K)) as [Len Tags].
 fold (secondMarker k C) in Len.
 set (gs:=passGaps (secondD k) (initialUpper k) (S (finalCall C)) (secondMarker k C)).
 fold gs in Len,Tags.
 assert (M:twoSize n q+length gs<=limit (Pnx (upperP k))).
 { rewrite Len. unfold secondSize in U. fold k in U. lia. }
 destruct (pass_second_prefix (S n) (upperP k) _ gs (olderTwo k C B) c L V M Tags A)
   as (dst & Path & End).
 rewrite Len in End. exists dst. exact (conj Path End).
Qed.

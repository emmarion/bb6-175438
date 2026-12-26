From BusyCoq Require TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e437_six lin3e554_source lin3e653_start lin3e668_law lin3e671_law lin3e702_case lin3e716_iter lin3e719_back lin3e724_law lin3e725_law lin3e725_space lin3e727_object lin3e727_rewind lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e223_place lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e716_iter lin3e702_case.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e505_pay.exitPay finalCall.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper.
From L3 Require Import lin3e221_loop lin3e719_back lin3e724_law.
Local Open Scope nat_scope.
Local Opaque twoSize.
From L3 Require Import lin3e725_space.
Local Open Scope nat_scope.
Local Opaque rearAfter.
From L3 Require Import lin3e725_law lin3e727_object lin3e727_rewind.
Local Open Scope nat_scope.
Definition twoGuards k C :=
 let x:=horizonX k in second_guards k x (x/2) (secondTurns k C).
Definition afterTwo n q C :=
 let k:=level n in let P:=Pnx (upperP k) in
 twoSize n q+secondTurns k C*(P+3)+horizonX k/2.
Theorem sweep_second n q C B c :
 let k:=level n in
 7<=k -> C=rootDate k -> lowerBand k q -> wideRoom k q ->
 twoGuards k C -> beforeTurns n q C B c ->
 exists dst,c -[tm]->* dst /\
 scanning (S n) 10 false (Pnx (upperP k)) (afterTwo n q C) B dst.
Proof.
 intros k K D H J G A. pose proof (root_date k K) as F. rewrite <-D in F.
 destruct (budget_two n q C K H J F D) as (L & V & U).
 pose proof (proj1 (final_bounds k C K F)) as M.
 set (P:=Pnx (upperP k)) in *. set (x:=horizonX k) in *.
 assert (Q:64<=secondSize n q C) by (unfold secondSize;lia).
 destruct (second_rewind (S n) k x (x/2) B (secondTurns k C) K (le_n _) G
    true (secondSize n q C) c Q ltac:(fold k P x in U |- *;lia) A) as (dst & y & Path & Out & E).
 assert (Z:savedCount (secondD k) (initialUpper k) x (x/2) (secondTurns k C)=secondMarker k C).
 { unfold secondTurns,secondMarker. cbn [savedCount]. fold x. replace (x+(finalCall C-x)) with (finalCall C) by lia. reflexivity. }
 rewrite Z in E. unfold secondSize in E. fold k P in E.
 exists dst. split;[exact Path|]. replace (afterTwo n q C) with y by (unfold afterTwo;fold k P x;lia). exact Out.
Qed.

From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e537_cross lin3e93_sweep lin3e619_guard lin3e526_scan lin3e525_tick lin3e530_ledger lin3e570_row lin3e570_block lin3e391_narrow lin3e229_hit lin3e573_order.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rowPrice hitY hitValue.
Import ListNotations.
Definition initialHit d r :=
 hitY (dP d) (rowIn d r 0) (rowIn d r 1) (rowPrice d r 2).
Lemma scan_second d r :
 (forall h,h<3 -> rowFund d r h) ->
 loneAdmission d (rowIn d r 0) /\ budgeted d (rowIn d r 1) [] /\
 scanned d (rowIn d r 2) [rowIn d r 1] /\
 lastPaid (dP d) (rowIn d r 2) [rowIn d r 1]=rowPrice d r 2.
Proof.
 intros F. pose proof (F 2 ltac:(lia)) as A.
 pose proof (proj1 (proj2 (proj1 (proj1 A)))) as L.
 assert (Y:rowList d r 2=[rowIn d r 1]).
 { change ([tagged (dlam d) (dkap d) r 2 0]=[rowIn d r 1]).
   rewrite (first_tagged _ _ _ L 1). reflexivity. }
 split;[exact (F 0 ltac:(lia))|]. split;[exact (proj1 (F 1 ltac:(lia)))|].
 rewrite <-Y. destruct (price_position d r 2 L) as [P Q].
 split;[|exact P]. exact (conj (proj1 A) (conj (proj2 A) (eq_trans P (eq_sym Q)))).
Qed.
Local Transparent rowPrice.
Lemma first_hit d r :
 RegA (dP d) -> (0<=capital d r)%Z ->
 (forall h,h<3 -> rowFund d r h) ->
 (0<=initialHit d r /\ 4*initialHit d r<=p4 (2*S (dP d)+2))%Z.
Proof.
 intros R B F. destruct (scan_second _ _ F) as (A & T & _).
 pose proof (proj1 T) as D. pose proof (proj1 (proj2 D)) as L.
 assert (Z0:forall i,i<=1 -> rowPrice d r i=rowIn d r i).
 { intros i I0. unfold rowIn. unfold rowPrice. rewrite Nat.div_small by lia.
   pose proof (first_tagged _ (dkap d) r L i) as Q. unfold tagged in Q.
   replace (S i-1) with i in Q by lia. exact Q. }
 pose proof (proj1 (price_bounds _ _ _ (F 0 ltac:(lia)))) as Y.
 pose proof (row_order d r 0 2 D B ltac:(lia)) as J.
 pose proof (price_bounds _ _ _ (F 1 ltac:(lia))) as C.
 pose proof (proj2 (price_bounds _ _ _ (F 2 ltac:(lia)))) as W.
 rewrite (Z0 0 ltac:(lia)) in Y,J. rewrite (Z0 1 ltac:(lia)) in C.
 pose proof (narrow_value d _ _ _ D R (conj Y J) (proj1 C) (proj2 C) W) as E.
 rewrite (pair_hit d _ _ _ R A T) in E. exact E.
Qed.

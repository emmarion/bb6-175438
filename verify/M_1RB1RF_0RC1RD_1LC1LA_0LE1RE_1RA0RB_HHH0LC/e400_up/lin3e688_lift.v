From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e572_depth lin3e583_depth lin3e599_lift lin3e623_lift.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem stack_projection C g send I (rows:nat->rowData) depth v :
 (forall j,j<depth -> routeLink I (rows j) (rows (S j))) ->
 routeFrom (rows 0) I v ->
 exists u,routeFrom (rows depth) I u /\ forall q p e dep P,
 callPlan C g send (rows depth) u q p e dep P ->
 callPlan C g send (rows 0) v (Nat.iter depth parentDate q) p e (depth+dep) P.
Proof.
 intros L T. induction depth as [|d IH].
 - exists v. split;[exact T|]. intros q p e dep P H. exact H.
 - destruct (IH (fun j J=>L j ltac:(lia))) as (u & U & F).
   destruct (call_lift C g send _ _ _ _ (L d ltac:(lia)) U) as (y & Y & B).
   exists y. split;[exact Y|]. intros q p e dep P A.
   assert (E:Nat.iter (S d) parentDate q=Nat.iter d parentDate (parentDate q)).
   { clear. induction d as [|d IH];[reflexivity|]. exact (f_equal parentDate IH). }
   rewrite E. replace (S d+dep) with (d+S dep) by lia.
   exact (F _ _ _ _ _ (B _ _ _ _ _ A)).
Qed.

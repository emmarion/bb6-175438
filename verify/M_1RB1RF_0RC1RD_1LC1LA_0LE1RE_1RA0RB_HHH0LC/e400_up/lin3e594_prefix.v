From Coq Require Import List Arith ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e34_tr lin3e41_tow lin3e530_ledger lin3e570_row lin3e573_order.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition saved d r u j := ledger (dlam d) (dkap d) r u j.
Definition passGaps d r u j := gapsOf (dP d) (saved d r u j).
Definition records d r u j :=
 Forall (fun v=>(dlo d<=v<=dM d)%Z) (saved d r u j).
Lemma paid_gaps d r u j :
 LvD d -> records d r u j ->
 map gz (passGaps d r u j)=map (gOut (KR (dP d))) (saved d r u j) /\
 Forall (fun g=>(4096<=g)%N) (passGaps d r u j).
Proof.
 intros (_ & _ & _ & _ & _ & D & _) W. unfold passGaps,gapsOf.
 unfold records in W. rewrite Forall_forall in W. rewrite map_map,Forall_map,Forall_forall.
 split;[apply map_ext_in|];intros x X;specialize (D _ (W x X));unfold gz,gOut.
 - rewrite Z2N.id by lia. lia.
 - lia.
Qed.
Lemma scan_record d r u j :
 LvD d -> records d r u j -> j<=u ->
 let P:=dP d in let a:=rowIn d r u in let gs:=map gz (passGaps d r u j) in
 rAt (KR P) a gs=valueAt d r u j /\
 removelast (trR (KR P) a gs)=map (valueAt d r u) (seq 0 j).
Proof.
 intros D R H P a gs. unfold gs. rewrite (proj1 (paid_gaps _ _ _ _ D R)).
 change (rAt (KR P) a (map (gOut (KR P)) (saved d r u j))=valueAt d r u j /\
  removelast (newL P a (saved d r u j))=map (valueAt d r u) (seq 0 j)).
 rewrite <-(trR_last (KR P) _ _). unfold a,saved,rowIn.
 split.
 - exact (last_ledger _ _ _ (proj1 (proj2 D)) u j P H).
 - rewrite drop_ledger by (exact (proj1 (proj2 D)) || exact H).
   unfold ledger,tagged. replace (S u-1) with u by lia. reflexivity.
Qed.

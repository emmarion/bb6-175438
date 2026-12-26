From Coq Require Import List Arith ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e15_cross lin3e34_tr lin3e41_tow lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e594_pass lin3e544_head lin3e94_trunc.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition intact d r u j := solid (dP d) (saved d r u j).
Lemma take_intact d r u m j :
 j<=m -> intact d r u m ->
 intact d r u j /\ firstn j (passGaps d r u m)=passGaps d r u j.
Proof.
 intros J X. assert (E:firstn j (saved d r u m)=saved d r u j).
 { unfold saved,ledger. rewrite firstn_map,firstn_seq94 by exact J. reflexivity. }
 split.
 - unfold intact,solid in *. rewrite <-E. rewrite <-(firstn_skipn j _) in X.
   exact (proj1 (proj1 (Forall_app _ _ _) X)).
 - unfold passGaps,gapsOf. rewrite firstn_map,E. reflexivity.
Qed.
Lemma solid_gaps d r u j :
 LvD d -> intact d r u j ->
 map gz (passGaps d r u j)=map (gOut (KR (dP d))) (saved d r u j) /\
 Forall (fun g=>(4096<=g)%N) (passGaps d r u j).
Proof.
 intros _ W. unfold passGaps,gapsOf.
 unfold intact,solid in W. rewrite Forall_forall in W. rewrite map_map,Forall_map,Forall_forall.
 split;[apply map_ext_in|];intros x X;specialize (W x X);unfold gz,gOut.
 - rewrite Z2N.id by lia. lia.
 - lia.
Qed.
Lemma solid_record d r u j :
 LvD d -> intact d r u j -> j<=u ->
 let P:=dP d in let a:=rowIn d r u in let gs:=map gz (passGaps d r u j) in
 rAt (KR P) a gs=valueAt d r u j /\
 removelast (trR (KR P) a gs)=map (valueAt d r u) (seq 0 j).
Proof.
 intros D R H P a gs. unfold gs. rewrite (proj1 (solid_gaps _ _ _ _ D R)).
 change (rAt (KR P) a (map (gOut (KR P)) (saved d r u j))=valueAt d r u j /\
  removelast (newL P a (saved d r u j))=map (valueAt d r u) (seq 0 j)).
 rewrite <-(trR_last (KR P) _ _). unfold a,saved,rowIn.
 split.
 - exact (last_ledger _ _ _ (proj1 (proj2 D)) u j P H).
 - rewrite drop_ledger by (exact (proj1 (proj2 D)) || exact H).
   unfold ledger,tagged. replace (S u-1) with u by lia. reflexivity.
Qed.
Theorem solid_pass d r u j :
 LvD d -> intact d r u j -> j<=u -> paidSteps d r u j ->
 CrossG [dcl d] (dP d) (rowIn d r u) (passGaps d r u j).
Proof.
 intros D R H W. apply partial_scan;[exact (proj2 (solid_gaps _ _ _ _ D R))|].
 rewrite (proj2 (solid_record _ _ _ _ D R H)).
 rewrite Forall_map,Forall_forall. intros i J. apply in_seq in J. apply W. lia.
Qed.

From Coq Require Import List Arith ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e8_arith lin3e9_unit lin3e9_inv lin3e15_ucls lin3e15_cross lin3e41_tow lin3e570_row lin3e573_order lin3e594_prefix.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma partial_scan cl P gs r :
 Forall (fun g=>(4096<=g)%N) gs ->
 Forall (fun x=>(0<=x)%Z /\ LandG cl P (Z.to_N x))
    (removelast (trR (KR P) r (map gz gs))) ->
 CrossG [cl] P r gs.
Proof.
 intro H. revert r. induction H as [|g gs G F IH];intros r A;[exact I|].
 set (v:=(gz g+4*r-KR P)%Z).
 cbn [map trR] in A. fold v in A.
 assert (E:removelast (r::trR (KR P) v (map gz gs))=
    r::removelast (trR (KR P) v (map gz gs))) by (destruct gs;reflexivity).
 rewrite E in A. destruct (Forall_inv A) as [B W].
 split;[exact B|]. split;[exists cl;split;[left;reflexivity|exact W]|].
 exact (conj G (IH v (Forall_inv_tail A))).
Qed.
Definition paidSteps d r u j :=
 forall i,i<j -> let x:=valueAt d r u i in
 (0<=x)%Z /\ LandG (dcl d) (dP d) (Z.to_N x).
Theorem pass_to d r u j :
 LvD d -> records d r u j -> j<=u -> paidSteps d r u j ->
 CrossG [dcl d] (dP d) (rowIn d r u) (passGaps d r u j).
Proof.
 intros D R H W. apply partial_scan;[exact (proj2 (paid_gaps _ _ _ _ D R))|].
 rewrite (proj2 (scan_record _ _ _ _ D R H)).
 rewrite Forall_map,Forall_forall. intros i J. apply in_seq in J. apply W. lia.
Qed.

From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e257_exit lin3e257_gate lin3e9_inv.
Import ListNotations.
From L3 Require Import lin3e313_index lin3e15_cross lin3e8_arith lin3e27_inv lin3e315_prefix.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition trim st j : lst :=
 let '(rs,G,a,b):=st in (firstn j rs,G,a,b).
Lemma trim_inv d st j :
 InvLd d st -> InvLd d (trim st j).
Proof.
 destruct st as [[[rs G] a] b]. intros [T U]. split.
 - exact (TrGL_firstn _ _ _ _ _ _ rs j T).
 - exact U.
Qed.
Theorem prefix_exit d st r j :
 LvD d -> InvLd d st -> Firstd d r (rsOf st) -> (j<=length (rsOf st))%nat ->
 rAt (KR (dP d)) r (map gz (prefix_gaps d st j))=outR d r j /\
 (roomR d r j <-> outR d r j<=dM d).
Proof.
 intros D A F B.
 assert (C:rsOf (trim st j)=firstn j (rsOf st)) by (destruct st as [[[rs G] a] b];reflexivity).
 pose proof (retained_first d r st j D A F) as R.
 rewrite <-C in R.
 pose proof (trim_inv _ _ j A) as T.
 pose proof (scalar_exit _ _ _ D T R) as X.
 pose proof (scalar_room _ _ _ D T R) as Y.
 assert (J:length (rsOf (trim st j))=j) by (rewrite C,firstn_length,Nat.min_l;lia).
 rewrite J in X,Y. split;[|exact Y].
 unfold newLv in X. rewrite trR_last in X.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 D)))))) as Gap.
 unfold prefix_gaps. rewrite <-C.
 rewrite (gzL_gapsOf (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) Gap (rsOf (trim st j)) (proj1 (proj2 (proj1 T)))). exact X.
Qed.
Definition fault d r st j :=
 (j<=length (rsOf st))%nat /\ dM d<outR d r j /\
 forall i,(i<j)%nat -> outR d r i<=dM d.
Theorem cut_row d st r :
 let j:=first_bad d r (length (rsOf st)) in
 LvD d -> InvLd d st -> Firstd d r (rsOf st) -> dM d<outR d r (length (rsOf st)) ->
 fault d r st j /\ CrossG [dcl d] (dP d) r (prefix_gaps d st j).
Proof.
 intros j D A F N.
 pose proof (proj2 (proj2 (retained_first d r st 0 D A F))) as V.
 pose proof (proj1 (proj2 D)) as L.
 destruct (cut_at d r _ L V (fun H=>Z.lt_irrefl _ (Z.lt_le_trans _ _ _ N
    (proj1 (scalar_room d st r D A F) H)))) as [J Cut].
 fold j in J,Cut. split;[|exact (valid_prefix _ _ _ _ D A F J (fun i B=>proj1 (Cut i) B))].
 split;[exact J|]. split.
 - apply Z.nle_gt. intro Y. exact (Nat.lt_irrefl j
     (proj2 (Cut j) (proj2 (proj2 (prefix_exit d st r j D A F J)) Y))).
 - intros i H. exact (proj1 (proj2 (prefix_exit d st r i D A F ltac:(lia))) (proj1 (Cut i) H)).
Qed.

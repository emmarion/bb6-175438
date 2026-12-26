From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e34_tr lin3e537_cross lin3e530_ledger lin3e570_row lin3e15_ucls lin3e503_direct lin3e525_pass lin3e573_order.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition individualTests d r u :=
 (forall j,j<=u/2 -> LandG (dcl d) (dP d) (Z.to_N (valueAt d r u j))) /\
 merge_test (dP d) (dD0 d) (rowPrice d r u).
Lemma row_markers d r u :
 LvD d ->
 newL (dP d) (rowIn d r u) (rowList d r u)=
  map (valueAt d r u) (seq 0 (S (u/2))).
Proof.
 intro D. unfold rowIn,rowList. rewrite rewrite_ledger by
   (exact (proj1 (proj2 D)) || (pose proof (Nat.Div0.mul_div_le u 2);lia)).
 unfold ledger,tagged. replace (S u-1) with u by lia. reflexivity.
Qed.
Lemma fund_range d r m u :
 LvD d -> RegA (dP d) -> (0<=capital d r)%Z -> priceRange d r m ->
 u<=maxAge m -> individualTests d r u -> rowFund d r u.
Proof.
 intros D R B F H [L A]. split.
 - split;[exact D|]. split;[pose proof (proj1 (proj1 R));lia|].
   unfold tested. rewrite (row_markers _ _ _ D).
   unfold rowList,ledger,tagged. rewrite !Forall_map,!Forall_forall.
   split;intros j J;apply in_seq in J.
   + apply (valid_mark d r m (u-1) j D B F ltac:(lia)).
     pose proof (Nat.div_mod (u-1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (u-1) 2 ltac:(lia)).
     pose proof (Nat.Div0.mul_div_le u 2). lia.
   + exact (conj (valid_mark d r m u j D B F H ltac:(lia)) (L j ltac:(lia))).
 - rewrite (proj1 (price_position d r u (proj1 (proj2 D)))). exact A.
Qed.
Lemma lone_funded d r : rowFund d r 0 <-> loneAdmission d r.
Proof. reflexivity. Qed.

(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e110_to_h08_path e229_to_e549_four e246_to_i25_sizes e27_to_e38_up e343_to_e695_law e39_to_w08_pow e503_to_e538_tests.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e573_scan.
Import lin3e41_tow lin3e42_fast lin3e34_tr lin3e537_cross lin3e530_ledger lin3e570_row lin3e15_ucls lin3e503_direct lin3e525_pass lin3e573_order.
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
End lin3e573_scan.

Module lin3e579_late.
Import lin3e41_tow lin3e573_order lin3e579_age lin3e522_pattern lin3e573_scan lin3e42_fast.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma aligned_tests d r m u :
 LvD d -> dent d=false -> RegA (dP d) -> (0<=capital d r)%Z ->
 priceRange d r m -> u<=maxAge m -> alignedScan d r u ->
 individualTests d r u.
Proof.
 intros D H R B F U A.
 pose proof (valid_mark d r m u 0 D B F U (Nat.le_0_l _)) as Lo.
 pose proof (valid_mark d r m u (u/2) D B F U (le_n _)) as Hi.
 pose proof (fun j J=>valid_mark d r m u j D B F U J) as V.
 destruct D as (_ & _ & Cl & L & Land & _ & E & W & G & D0 & Hi0 & _ & _ & _ & Y).
 rewrite H in W. split.
 - intros j J. exact (Land _ (A j J) (V j J)).
 - assert (P:4<=dP d) by (pose proof (proj1 (proj1 R));(clear - H0;lia)).
   pose proof (A _ (le_n _)) as X.
   exact (any_pattern (dP d) P _ _ eq_refl E G (dcl d) (dk0 d) (dh d) (dc d)
     (valueAt d r u (u/2)) Cl ltac:(clear - Hi L P;lia) (Land _ X Hi) Y ltac:(clear - D0 Hi Hi0 L Lo P X;lia) X W).
Qed.
End lin3e579_late.

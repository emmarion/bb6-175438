From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e530_ledger lin3e573_order lin3e570_row lin3e579_age lin3e573_scan lin3e42_fast lin3e579_speed lin3e584_row lin3e584_plan lin3e585_age lin3e585_marks lin3e567_order lin3e522_pattern lin3e525_pass lin3e587_edge.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma mark_in_range d r m u j :
 LvD d -> (0<=capital d r)%Z -> inRange d r m -> u<=m -> j<=u/2 ->
 (dlo d<=valueAt d r u j<=dM d)%Z.
Proof.
 intros D B [L U] H J. pose proof (Nat.Div0.mul_div_le u 2).
 split.
 - pose proof (mark_order d r 0 0 u j D B ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as V.
   unfold valueAt,passAt in V. rewrite marker_zero in V by exact (proj1 (proj2 D)).
   exact (Z.le_trans _ _ _ L V).
 - pose proof (Nat.Div0.mul_div_le (m) 2).
   refine (Z.le_trans _ _ _ (mark_order d r u j (m) (m/2) D B ltac:(lia) ltac:(lia) H _) U).
   transitivity (u/2);[exact J|apply Nat.div_le_mono;lia].
Qed.
Lemma fund_inside d r m u :
 LvD d -> RegA (dP d) -> (0<=capital d r)%Z -> inRange d r m ->
 u<=m -> individualTests d r u -> rowFund d r u.
Proof.
 intros D R B F H [L A]. split.
 - split;[exact D|]. split;[pose proof (proj1 (proj1 R));lia|].
   unfold tested. rewrite (row_markers _ _ _ D).
   unfold rowList,ledger,tagged. rewrite !Forall_map,!Forall_forall.
   split;intros j J;apply in_seq in J.
   + apply (mark_in_range d r m (u-1) j D B F ltac:(lia)).
     pose proof (Nat.div_mod (u-1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (u-1) 2 ltac:(lia)).
     pose proof (Nat.Div0.mul_div_le u 2). lia.
   + exact (conj (mark_in_range d r m u j D B F H ltac:(lia)) (L j ltac:(lia))).
 - rewrite (proj1 (price_position d r u (proj1 (proj2 D)))). exact A.
Qed.
Lemma aligned_inside d r m u :
 LvD d -> dent d=false -> RegA (dP d) -> (0<=capital d r)%Z ->
 inRange d r m -> u<=m -> alignedScan d r u ->
 individualTests d r u.
Proof.
 intros D H R B F U A.
 pose proof (mark_in_range d r m u 0 D B F U (Nat.le_0_l _)) as Lo.
 pose proof (mark_in_range d r m u (u/2) D B F U (le_n _)) as Hi.
 pose proof (fun j J=>mark_in_range d r m u j D B F U J) as V.
 destruct D as (_ & _ & Cl & L & Land & _ & E & W & G & D0 & Hi0 & _ & _ & _ & Y).
 rewrite H in W. split.
 - intros j J. exact (Land _ (A j J) (V j J)).
 - assert (P:4<=dP d) by (pose proof (proj1 (proj1 R));lia).
   pose proof (A _ (le_n _)) as X.
   exact (any_pattern (dP d) P _ _ eq_refl E G (dcl d) (dk0 d) (dh d) (dc d)
     (valueAt d r u (u/2)) Cl ltac:(lia) (Land _ X Hi) Y ltac:(lia) X W).
Qed.
Lemma early_inside k z m u :
 let d:=profile k z in let r:=amount k z in
 60<=k -> z<=k -> startDigits k z -> (0<=capital d r)%Z ->
 inRange d r m -> u<=m ->
 (individualTests d r u <-> leftTests k z u).
Proof.
 intros d r K H V B P U.
 destruct (profile_ok k z K H) as [D R].
 split;[intros [A F];exact (conj (fun l L _=>A l L) (fun _=>F))|].
 intros [A F]. split.
 - intros l L. destruct (le_dec (k+2*rowIndex z+15) (speed (S (rowIndex z))*(u-l+3))) as [J|J].
   + pose proof (mark_in_range d r m u l D B P U L) as W.
     pose proof (proj1 (proj2 (proj2 (proj2 (proj2 D))))) as Land.
     exact (Land _ (proj2 (mark_date k z u l K H V ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)) J) W).
   + exact (A l L J).
 - destruct (le_dec (k+2*rowIndex z+15) (speed (S (rowIndex z))*(u-u/2+3))) as [J|J].
   + exact (proj2 (aligned_inside d r m u D eq_refl R B P U (proj2 (scan_date k z u K H V) J))).
   + exact (F J).
Qed.

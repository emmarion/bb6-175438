From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e530_ledger lin3e570_row lin3e27_geo lin3e523_paid lin3e524_update lin3e555_order lin3e567_order.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition valueAt d r := passAt (dlam d) (dkap d) r.
Definition capital d r := vL (dlam d) (dkap d) r.
Lemma mass_mark d r h j :
 LvD d -> j<=h ->
 (capital d (valueAt d r h j)=gainAt (dlam d) h j*capital d r)%Z.
Proof.
 intros D J. unfold capital,valueAt,passAt,inputAt,gainAt.
 rewrite exit_mass,scaled_mass by (exact (proj1 (proj2 D)) || lia). ring.
Qed.
Theorem mark_order d r u j v m :
 LvD d -> (0<=capital d r)%Z -> j<=u -> m<=v -> u<=v -> j<=m ->
 (valueAt d r u j<=valueAt d r v m)%Z.
Proof.
 intros D B J M H A. pose proof (proj1 (proj2 D)) as L.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ B (gain_order (dlam d) u j v m L J M H A)) as E.
 rewrite <-(mass_mark d r u j D J),<-(mass_mark d r v m D M) in E.
 unfold capital,vL in E. apply (proj2 (Z.mul_le_mono_pos_l _ _ (dlam d-1) ltac:(lia))).
 exact (proj2 (Z.add_le_mono_r _ _ _) E).
Qed.
Lemma row_order d r u v :
 LvD d -> (0<=capital d r)%Z -> u<=v -> (rowPrice d r u<=rowPrice d r v)%Z.
Proof.
 intros D B H. apply mark_order;try assumption;
   [pose proof (Nat.Div0.mul_div_le u 2)|pose proof (Nat.Div0.mul_div_le v 2)|apply Nat.div_le_mono];lia.
Qed.
Definition maxAge m := 8+4*m.
Definition priceRange d r m :=
 (dlo d<=r /\ rowPrice d r (maxAge m)<=dM d)%Z.
Lemma valid_mark d r m u j :
 LvD d -> (0<=capital d r)%Z -> priceRange d r m -> u<=maxAge m -> j<=u/2 ->
 (dlo d<=valueAt d r u j<=dM d)%Z.
Proof.
 intros D B [L U] H J. pose proof (Nat.Div0.mul_div_le u 2).
 split.
 - pose proof (mark_order d r 0 0 u j D B ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as V.
   unfold valueAt,passAt in V. rewrite marker_zero in V by exact (proj1 (proj2 D)).
   exact (Z.le_trans _ _ _ L V).
 - pose proof (Nat.Div0.mul_div_le (maxAge m) 2).
   refine (Z.le_trans _ _ _ (mark_order d r u j (maxAge m) (maxAge m/2) D B ltac:(lia) ltac:(lia) H _) U).
   transitivity (u/2);[exact J|apply Nat.div_le_mono;lia].
Qed.

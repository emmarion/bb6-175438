From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e35_hcr lin3e83_law lin3e92_crossz lin3e92_inv lin3e134_tok lin3e134_inst lin3e707_token lin3e108_end lin3e708_poly lin3e708_power lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma small_lean k p r : (3<=k)%nat ->
 (1<=p<PK k)%nat -> 3*(UKg p-Z.of_N r)+14<capK k.
Proof.
 intros K (A & B). rewrite UKg_gen by exact A.
 pose proof (pow4_L p) as L. rewrite <-p4_eq in L.
 rewrite capK_L by exact K. pose proof (pow4_L (PK k)) as E. rewrite <-p4_eq,p4S' in E.
 assert (G:p4 (S p)<=p4 (PK k)) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
 lia.
Qed.
Lemma lean_token k i j :
 (3<=k)%nat -> (2<=j)%nat -> expOK i j ->
 14<tokJ k i j<capK k ->
 64*p4 (P0K k)<=tokJ k i j-2 /\ broad k (mark k i j) /\ rN (mark k i j)=1%nat.
Proof.
 intros K J E (L & U).
 assert (C:2^pK k<=5*Yq k i j).
 { destruct (Z_lt_ge_dec (5*Yq k i j) (2^pK k));[|lia].
   pose proof (proj2 (cross_Y k K i j J E) l). lia. }
 assert (F:15*Yq k i j<4*2^pK k).
 { destruct (Z_le_gt_dec (4*2^pK k) (15*Yq k i j));[|lia].
   pose proof (proj2 (full_Y k K i j J E) l). lia. }
 destruct (Yq_form k i j J E) as (z & D & Z).
 rewrite D in C,F.
 pose proof (lean_room _ _ _ (proj1 (A_big k K)) (u_le k K) Z C F) as R.
 rewrite <- (tokJ_TA k i j z ltac:(lia) D),<- (proj1 (power_units k)) in R.
 split;[exact R|]. pose proof (large_scale k K). unfold mark,broad,rN. split.
 - rewrite Z2N.id by lia. rewrite capK_L in U by exact K.
   pose proof (pow4_L (PK k)) as V. rewrite <-p4_eq,p4S' in V. lia.
 - apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia.
   exact (gap_m4a k i j J E).
Qed.
Definition leanGap k i j :=
 let t:=tokJ k (i+2) j in
 Z.to_N (Z.of_N (mark k i j)-4*((t-14)/3)-12).
Theorem lean_price k i j :
 (3<=k)%nat -> (2<=j)%nat -> expOK i j ->
 14<tokJ k (i+2) j<capK k ->
 broad k (leanGap k i j) /\ rN (leanGap k i j)=1%nat.
Proof.
 intros K J E (L & U).
 assert (D:15*Yq k (i+2) j<4*2^pK k).
 { destruct (Z_le_gt_dec (4*2^pK k) (15*Yq k (i+2) j));[|lia].
   pose proof (proj2 (full_Y k K (i+2) j J ltac:(unfold expZ,expOK in *;lia)) l). lia. }
 rewrite (Yq_i2 k K i j E) in D.
 pose proof (A_big k K) as (P & _).
 pose proof (proj2 (band_Y k K i j J E) ltac:(lia)) as Y.
 pose proof (proj2 (cross_Y k K i j J E) ltac:(lia)) as X.
 destruct (mark_price k i j K J E X) as ((_ & Hi) & _).
 pose proof (gap_m4a k i j J E) as W.
 rewrite cap_A in U by exact K.
 destruct (power_units k) as (B & C).
 pose proof (proj2 (large_scale k K)) as G.
 unfold leanGap,mark,broad,rN in *. cbv zeta.
 rewrite Z2N.id in Hi by lia. rewrite Z2N.id by lia.
 split.
 - rewrite Z2N.id by lia. lia.
 - apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia.
   rewrite shift_m4,Z2N.id by lia. exact W.
Qed.
Lemma lean_floor k p r t :
 (1<=p)%nat -> 64*p4 (P0K k)<=t-2 ->
 t<=3*(UKg p-Z.of_N r)+14 -> (P0K k<=p)%nat.
Proof.
 intros A L H. rewrite UKg_gen in H by exact A.
 destruct (le_dec (P0K k) p) as [J|J];[exact J|].
 pose proof (pow4_L p) as E. rewrite <-p4_eq in E.
 assert (G:p4 (S p)<=p4 (P0K k)) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
 lia.
Qed.

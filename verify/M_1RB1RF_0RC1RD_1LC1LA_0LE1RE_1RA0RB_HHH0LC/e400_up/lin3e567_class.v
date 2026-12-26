From L3 Require lin3e252_amount lin3e252_range lin3e27_geo lin3e39_inst lin3e39_link lin3e40_w4 lin3e41_fin lin3e516_digit lin3e555_age lin3e555_class lin3e93_sweep lin3e9_inv.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e27_geo lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e9_inv lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e522_origin.highAge lin3e229_hit.hitY.
From L3 Require Import lin3e555_age.
From Coq Require Import Znumtheory.
From L3 Require Import lin3e252_amount lin3e252_range lin3e39_inst lin3e39_link lin3e41_fin lin3e40_w4 lin3e555_class lin3e516_digit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque budget4 lift4 lam3 kap3K lin3e252_poly.weight4 lamT kapT.
Definition diagonalAge k a b j :=
 Nat.iter j (reG (lamT 2) (kapT k 2)) (budget4 k (ageValue k a b)).
Lemma fourth_prime : rel_prime 4 (15*(lamT 2-1)).
Proof. apply Zgcd_1_rel_prime. reflexivity. Qed.
Lemma fourth_late k a b j :
 (60<=k)%nat -> (k+10<=41+16*a)%nat ->
 diagonalAge k a b j mod mZ (k+9)=c4h k.
Proof.
 intros K H. rewrite c4h_eq.
 apply (proj2 (class_divides _ _ _ _ _
    (res_tower k (k+9) 2 ltac:(lia) (Hj9 k ltac:(lia))) fourth_prime)).
 unfold diagonalAge,mZ. rewrite <-p4_eq.
 pose proof (proj2 (odd_width _ _ (S (k+9)) (history_digit k a b K)) ltac:(lia)) as D.
 induction j as [|j IH].
 - change (p4 (S (k+9)) | 15*vL (lamT 2) (kapT k 2) (budget4 k (ageValue k a b))). rewrite (fourth_factor k (ageValue k a b)) by lia.
   rewrite Z.mul_assoc,(Z.mul_comm 15),<-Z.mul_assoc.
   apply Z.divide_mul_r. exact D.
 - change (p4 (S (k+9)) | 15*vL (lamT 2) (kapT k 2) (reG (lamT 2) (kapT k 2) (diagonalAge k a b j))). rewrite vL_reG.
   rewrite Z.mul_assoc,(Z.mul_comm 15),<-Z.mul_assoc.
   apply Z.divide_mul_r. exact IH.
Qed.

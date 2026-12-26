From L3 Require lin3e15_ucls lin3e20_zone lin3e252_amount lin3e252_range lin3e27_geo lin3e39_inst lin3e39_link lin3e39_ncfz lin3e40_w4 lin3e41_fin lin3e514_deficit lin3e516_digit lin3e537_cross lin3e537_single lin3e537_test lin3e538_tests lin3e550_first lin3e555_age lin3e565_tail lin3e566_law lin3e567_age lin3e567_class lin3e567_order lin3e567_tests lin3e596_digit lin3e597_order lin3e93_sweep lin3e9_inv.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e27_geo lin3e39_link lin3e93_sweep lin3e39_inst lin3e9_inv lin3e20_zone lin3e550_first lin3e537_cross lin3e41_fin lin3e514_deficit lin3e15_ucls lin3e516_digit lin3e555_age lin3e565_tail lin3e40_w4 lin3e566_law lin3e252_amount lin3e252_range lin3e567_tests lin3e567_class lin3e537_test lin3e567_age lin3e567_order lin3e537_single lin3e39_ncfz lin3e597_order lin3e596_digit lin3e538_tests.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lam3 kap3K lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice lin3e554_guard.upperValue ageValue lin3e230_cost.thirdGap lin3e257_div.bill lin3e227_upper.tollL lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save budget4 lamT kapT.
Lemma fourth_regular k a b j :
 (6<=k)%nat -> (k+10<=41+16*a)%nat ->
 diagonalAge k a b j mod mZ (k+9)=c4h k.
Proof.
 intros K H. rewrite c4h_eq.
 apply (proj2 (class_divides _ _ _ _ _
    (res_tower k (k+9) 2 ltac:(lia) (Hj9 k ltac:(lia))) fourth_prime)).
 unfold diagonalAge,mZ. rewrite <-p4_eq.
 pose proof (proj2 (odd_width _ _ (S (k+9)) (regular_digit k a b K)) ltac:(lia)) as D.
 induction j as [|j IH].
 - change (p4 (S (k+9)) | 15*vL (lamT 2) (kapT k 2) (budget4 k (ageValue k a b))). rewrite (fourth_factor k (ageValue k a b)) by lia.
   rewrite Z.mul_assoc,(Z.mul_comm 15),<-Z.mul_assoc.
   apply Z.divide_mul_r. exact D.
 - change (p4 (S (k+9)) | 15*vL (lamT 2) (kapT k 2) (reG (lamT 2) (kapT k 2) (diagonalAge k a b j))). rewrite vL_reG.
   rewrite Z.mul_assoc,(Z.mul_comm 15),<-Z.mul_assoc.
   apply Z.divide_mul_r. exact IH.
Qed.
Theorem regular_diagonal k a b j :
 let d:=(2+2*a)%nat in let v:=diagonalAge k a b j in
 (6<=k)%nat -> (8<=d /\ b<=d /\ 4*j<=d)%nat ->
 lo4K k<=v<=M4K k -> fourthTests k v.
Proof.
 intros d v K J B.
 destruct (le_dec 60 k) as [L|L];[exact (diagonal_tests k a b j L J B)|].
 set (P:=Pnx (upstairs k)).
 assert (H:(4<=P)%nat) by (unfold P,Pnx;lia).
 exact (next_tests P (k+9) (c4h k) (lamT 2) (kapT k 2) _ _ _ v H
     (lvg4_K k ltac:(lia)) B (fourth_regular k a b j K ltac:(unfold d in J;lia))).
Qed.
Local Open Scope nat_scope.
Theorem iff_regular ka x :
 6<=ka -> (lo4K ka<=x<=M4K ka)%Z ->
 (loneAdmission (d4K ka 0 0 0) x <-> fourthTests ka x).
Proof.
 intros K B. set (C:=Pnx (upstairs ka)).
 assert (U:4<=C) by (unfold C,Pnx;lia).
 pose proof (single_iff C (Z.to_N x) ltac:(lia)) as E.
 split.
 - intros [[_ [_ [_ T]]] M].
   change (Forall (fun r=>(lo4K ka<=r<=M4K ka)%Z /\ LandG ucb3 C (Z.to_N r)) [x]) in T.
   inversion T as [|? ? [_ A] _]. exact (conj (proj1 E A) M).
 - intros [A M]. split;[|exact M].
   split;[exact (lvg4_K ka ltac:(lia))|]. split;[exact U|].
   split;[constructor|].
   change (Forall (fun r=>(lo4K ka<=r<=M4K ka)%Z /\ LandG ucb3 C (Z.to_N r)) [x]).
   constructor;[exact (conj B (proj2 E A))|constructor].
Qed.
Local Open Scope Z_scope.
Theorem admt_regular k x h j :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat -> (j<=h /\ 2*j<=h+2)%nat ->
 let v:=thirdMarker k h j in
 lo4K k<=v<=M4K k -> loneAdmission (d4K k 0 0 0) v.
Proof.
 intros K X H [J M] v B. apply (proj2 (iff_regular k v K B)).
 unfold v in B |- *. rewrite (age_regular k x h j K X H J) in B |- *.
 apply regular_diagonal;try assumption;lia.
Qed.
Lemma lower_regular k x h j :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat -> (j<=h)%nat ->
 lo4K k<=thirdMarker k h j.
Proof.
 intros K X H J. pose proof (order_regular k x 0 0 h j K X H ltac:(lia) J ltac:(lia) ltac:(lia)) as E.
 unfold thirdMarker at 1 in E. rewrite marker_zero in E by exact third_growth.
 exact (Z.le_trans _ _ _ (proj1 (proj1 (band_regular k x K X))) E).
Qed.

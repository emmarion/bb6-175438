From L3 Require lin3e236_deposit lin3e252_formula lin3e252_range lin3e252_tiny lin3e27_geo lin3e39_inst lin3e40_l3 lin3e40_w4 lin3e523_paid lin3e530_ledger lin3e550_first lin3e550_gain lin3e554_guard lin3e554_source lin3e555_age lin3e565_seed lin3e565_tail lin3e566_law lin3e567_age lin3e576_gain lin3e596_price lin3e597_cut lin3e597_mass lin3e597_order.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e27_geo lin3e523_paid lin3e530_ledger lin3e39_inst lin3e550_gain lin3e550_first lin3e40_l3 lin3e554_source lin3e554_guard lin3e555_age lin3e565_seed lin3e565_tail lin3e40_w4 lin3e566_law lin3e252_formula lin3e252_range lin3e236_deposit lin3e252_tiny lin3e567_age lin3e597_order lin3e597_cut lin3e597_mass lin3e596_price lin3e576_gain.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lam3 kap3K lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice upperValue ageValue lin3e230_cost.thirdGap lin3e257_div.bill lin3e227_upper.tollL lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save lin3e252_amount.budget4 lamT kapT.
Lemma cheap_regular k x h j :
 (6<=k)%nat -> firstPrice k x -> (j<=h)%nat -> (h+j<thirdLength x)%nat ->
 thirdMarker k h j<=thirdValue k (h+j).
Proof.
 intros K X J H. pose proof third_growth as L.
 assert (M:3<=lamT 2) by (vm_compute;discriminate).
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (proj2 (band_regular k x K X))
   (unused_gain _ h j M J)) as E.
 rewrite <-(gain_regular k x h j K X ltac:(lia) J),<-scaled_mass in E.
 fold (inputAt (lamT 2) (kapT k 2) (thirdValue k 0) (h+j)) in E.
 rewrite <-(iter_regular k x (h+j) K X H) in E.
 unfold vL in E. apply (proj2 (Z.mul_le_mono_pos_l _ _ (lamT 2-1) ltac:(lia))).
 exact (proj2 (Z.add_le_mono_r _ _ _) E).
Qed.
Lemma space_regular k x a b :
 (6<=k)%nat -> firstPrice k x -> (a+b+10<x /\ b<=a+10)%nat ->
 tiny4 k (ageValue k a b).
Proof.
 intros K X [H J]. pose proof (kap3_positive k ltac:(lia)) as C.
 assert (A:0<=ageValue k a b).
 { pose proof (regular_order k 0 0 (a+b) b K ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E.
   rewrite !age_at in E by lia. replace (a+b-b)%nat with a in E by lia.
   pose proof (proj1 (first_band k K)) as B. unfold lo3K in B.
   change (initialUpper k<=ageValue k a b) in E. lia. }
 split;[exact A|]. split;[exact C|]. apply (reserve4 _ _ _ (M3K k) A C).
 - change ((4^Z.of_nat (front3 k)-(12*Z.of_nat (front3 k)+16))/4<=4^Z.of_nat (front3 k)).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (front3 k)) ltac:(lia)). lia.
 - set (u:=(a+b+10)%nat) in *.
   assert (U:upperValue k u b<=M3K k).
   { destruct (proj2 (regular_second k u K) (proj2 (X u) H)) as [[_ F] _].
     assert (B:(b<=u/2)%nat) by (apply Nat.div_le_lower_bound;unfold u;lia).
     exact (proj2 (proj1 (F b B))). }
   eapply Z.le_trans;[|exact (vL_mono' lam3 (proj1 high_scale) _ _ _ U)].
   rewrite age_at by (unfold u;lia). rewrite !age_mass.
   replace (Z.of_nat (u-b)) with (10+Z.of_nat a) by (unfold u;lia).
   rewrite Z.pow_add_r by lia. apply Z.eq_le_incl;ring.
Qed.
Theorem value_regular k x h :
 (6<=k)%nat -> firstPrice k x -> (14+4*h<x)%nat ->
 thirdValue k h<=M4K k.
Proof.
 intros K X H. pose proof (third_tail x ltac:(lia)) as T. unfold thirdDate in T.
 rewrite (budget_regular k x h K X ltac:(lia)).
 exact (proj2 (proj1 (fourth_range k _ ltac:(lia)
    (space_regular k x (3+2*h) (1+2*h) K X ltac:(lia))))).
Qed.
Local Open Scope nat_scope.
Theorem minimum_regular k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y -> x<=14+6*y.
Proof.
 intros K X (_ & H & F). apply Nat.le_ngt. intro L.
 pose proof (third_tail x ltac:(lia)) as T. unfold thirdDate in T.
 pose proof (Nat.Div0.mul_div_le y 2).
 apply (Nat.lt_irrefl y). assert (U:y<thirdLength x) by lia. apply (proj1 (F y U)). apply (proj2 (priced_regular k x y K X U)).
 exact (Z.le_trans _ _ _ (cheap_regular k x y (y/2) K X ltac:(lia) ltac:(lia))
    (value_regular k x (y+y/2) K X ltac:(lia))).
Qed.

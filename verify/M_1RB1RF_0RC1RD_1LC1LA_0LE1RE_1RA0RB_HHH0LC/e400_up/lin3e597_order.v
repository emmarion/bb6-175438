From L3 Require lin3e236_deposit lin3e252_formula lin3e252_range lin3e252_tiny lin3e27_geo lin3e39_inst lin3e40_l3 lin3e40_w4 lin3e523_paid lin3e524_update lin3e530_ledger lin3e550_first lin3e550_gain lin3e554_guard lin3e554_source lin3e555_age lin3e555_order lin3e565_seed lin3e565_tail lin3e566_law lin3e567_age lin3e567_class lin3e596_price lin3e597_mass.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e27_geo lin3e523_paid lin3e524_update lin3e530_ledger lin3e236_deposit lin3e39_inst lin3e550_gain lin3e550_first lin3e40_l3 lin3e554_source lin3e554_guard lin3e555_age lin3e555_order lin3e565_seed lin3e565_tail lin3e40_w4 lin3e566_law lin3e596_price lin3e252_formula lin3e252_tiny lin3e252_range lin3e567_age lin3e597_mass lin3e567_class.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lam3 kap3K lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice upperValue ageValue lin3e230_cost.thirdGap lin3e257_div.bill lin3e227_upper.tollL lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
Lemma zero_regular k x :
 (6<=k)%nat -> firstPrice k x ->
 tiny4 k (ageValue k 3 1).
Proof.
 intros K X. pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as H.
 pose proof (kap3_positive k ltac:(lia)) as C.
 assert (A:0<=ageValue k 3 1).
 { pose proof (regular_order k 0 0 4 1 K ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E.
   rewrite !age_at in E by lia.
   pose proof (proj1 (first_band k K)) as B. unfold lo3K in B.
   change (initialUpper k<=ageValue k 3 1) in E. lia. }
 split;[exact A|]. split;[exact C|]. apply (reserve4 _ _ _ (M3K k) A C).
 - change ((4^Z.of_nat (front3 k)-(12*Z.of_nat (front3 k)+16))/4<=4^Z.of_nat (front3 k)).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (front3 k)) ltac:(lia)). lia.
 - assert (U:upperValue k 14 1<=M3K k).
   { destruct (proj2 (regular_second k 14 K) (proj2 (X 14%nat) ltac:(lia))) as [[_ F] _].
     exact (proj2 (proj1 (F 1%nat ltac:(change (1<=7)%nat;lia)))). }
   eapply Z.le_trans;[|exact (vL_mono' lam3 (proj1 high_scale) _ _ _ U)].
   rewrite age_at by lia. rewrite !age_mass.
   change (Z.of_nat (14-1)) with 13. change (Z.of_nat 3) with 3.
   replace (lam3^13) with (lam3^10*lam3^3) by (rewrite <-Z.pow_add_r by lia;reflexivity).
   apply Z.eq_le_incl;ring.
Qed.
Theorem band_regular k x :
 (6<=k)%nat -> firstPrice k x ->
 lo4K k<=thirdValue k 0<=M4K k /\ 0<=vL (lamT 2) (kapT k 2) (thirdValue k 0).
Proof.
 intros K X. pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as L.
 pose proof (third_tail x ltac:(lia)) as T.
 rewrite (budget_regular k x 0 K X ltac:(unfold thirdDate in T;lia)).
 exact (fourth_range k _ ltac:(lia) (zero_regular k x K X)).
Qed.
Lemma iter_regular k x h :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 thirdValue k h=inputAt (lamT 2) (kapT k 2) (thirdValue k 0) h.
Proof.
 intros K X H. rewrite <-(formula_regular k x h K X H). exact (progression_regular k x h K X H).
Qed.
Lemma gain_regular k x h j :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat -> (j<=h)%nat ->
 vL (lamT 2) (kapT k 2) (thirdMarker k h j)=gainAt (lamT 2) h j*vL (lamT 2) (kapT k 2) (thirdValue k 0).
Proof.
 intros K X H J. unfold thirdMarker. rewrite (iter_regular k x h K X H).
 unfold inputAt,gainAt. rewrite exit_mass,scaled_mass by (exact third_growth || lia). ring.
Qed.
Lemma order_regular k x u j v m :
 (6<=k)%nat -> firstPrice k x -> (v<thirdLength x)%nat ->
 (j<=u)%nat -> (m<=v)%nat -> (u<=v)%nat -> (j<=m)%nat ->
 thirdMarker k u j<=thirdMarker k v m.
Proof.
 intros K X H J B U I. pose proof third_growth as L.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (proj2 (band_regular k x K X))
    (gain_order (lamT 2) u j v m L J B U I)) as E.
 rewrite <-(gain_regular k x u j K X ltac:(lia) J),<-(gain_regular k x v m K X H B) in E.
 unfold vL in E. apply (proj2 (Z.mul_le_mono_pos_l _ _ (lamT 2-1) ltac:(lia))).
 exact (proj2 (Z.add_le_mono_r _ _ _) E).
Qed.
Lemma age_regular k x h j :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat -> (j<=h)%nat ->
 thirdMarker k h j=diagonalAge k (3+2*(h-j)) (1+2*(h-j)) j.
Proof.
 intros K X H J.
 assert (E:forall t,(t<=h)%nat ->
   thirdValue k t=inputAt (lamT 2) (kapT k 2) (thirdValue k 0) t).
 { intros t B. rewrite <-(formula_regular k x t K X ltac:(lia)). apply (progression_regular k x);try assumption;lia. }
 unfold thirdMarker. rewrite (E h (le_n _)).
 change (passAt (lamT 2) (kapT k 2) (thirdValue k 0) h j=
    diagonalAge k (3+2*(h-j)) (1+2*(h-j)) j).
 rewrite read_marker by (exact third_growth || lia).
 rewrite <-(E (h-j)%nat ltac:(lia)),(budget_regular k x (h-j) K X ltac:(lia)). reflexivity.
Qed.

From L3 Require lin3e236_deposit lin3e252_formula lin3e252_range lin3e252_tiny lin3e27_geo lin3e39_inst lin3e40_l3 lin3e40_w4 lin3e550_first lin3e550_gain lin3e554_guard lin3e554_source lin3e555_age lin3e555_order lin3e555_price lin3e565_seed lin3e565_tail lin3e566_law lin3e567_identify.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e236_deposit lin3e550_gain.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e550_first lin3e40_l3.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e554_source lin3e554_guard.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e555_age.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
From L3 Require Import lin3e555_order lin3e555_price.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperValue ageValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque ageBase.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
From L3 Require Import lin3e554_guard.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque upperValue ageBase.
From L3 Require Import lin3e555_price.
Local Open Scope nat_scope.
Local Transparent ageBase.
From L3 Require Import lin3e555_order lin3e555_age.
Local Open Scope Z_scope.
Local Opaque upperValue ageValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
From L3 Require Import lin3e565_seed.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
From L3 Require Import lin3e565_tail lin3e40_w4 lin3e566_law lin3e252_formula lin3e252_range lin3e236_deposit lin3e555_age.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lamT kapT.
From L3 Require Import lin3e567_identify lin3e252_tiny lin3e555_order lin3e565_tail.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e271_full.train_cost lin3e288_reserve.save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e566_law lin3e39_inst.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lamT kapT lam3 kap3K.
Lemma age_reserve k x a b :
 (60<=k)%nat -> firstPrice k x -> (a+b+10<x /\ b<=a+10)%nat ->
 tiny4 k (ageValue k a b).
Proof.
 intros K X [H J]. pose proof (kap3_positive k ltac:(lia)) as C.
 assert (A:0<=ageValue k a b).
 { pose proof (upper_order k 0 0 (a+b) b K ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E.
   rewrite !age_at in E by lia. replace (a+b-b)%nat with a in E by lia.
   pose proof (proj1 (base_band k K)) as B. unfold lo3K in B.
   change (initialUpper k<=ageValue k a b) in E. lia. }
 split;[exact A|]. split;[exact C|]. apply (reserve4 _ _ _ (M3K k) A C).
 - change ((4^Z.of_nat (front3 k)-(12*Z.of_nat (front3 k)+16))/4<=4^Z.of_nat (front3 k)).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (front3 k)) ltac:(lia)). lia.
 - set (u:=(a+b+10)%nat) in *.
   assert (U:upperValue k u b<=M3K k).
   { destruct (proj2 (second_exact k u K) (proj2 (X u) H)) as [[_ F] _].
     assert (B:(b<=u/2)%nat) by (apply Nat.div_le_lower_bound;unfold u;lia).
     exact (proj2 (proj1 (F b B))). }
   eapply Z.le_trans;[|exact (vL_mono' lam3 (proj1 high_scale) _ _ _ U)].
   rewrite age_at by (unfold u;lia). rewrite !age_mass.
   replace (Z.of_nat (u-b)) with (10+Z.of_nat a) by (unfold u;lia).
   rewrite Z.pow_add_r by lia. apply Z.eq_le_incl;ring.
Qed.
Theorem early_value k x h :
 (60<=k)%nat -> firstPrice k x -> (14+4*h<x)%nat ->
 thirdValue k h<=M4K k.
Proof.
 intros K X H. pose proof (third_tail x ltac:(lia)) as T. unfold thirdDate in T.
 rewrite (third_budget k x h K X ltac:(lia)).
 exact (proj2 (proj1 (fourth_range k _ ltac:(lia)
    (age_reserve k x (3+2*h) (1+2*h) K X ltac:(lia))))).
Qed.

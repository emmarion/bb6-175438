From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e216_room lin3e213_train lin3e371_end lin3e368_opening lin3e375_size lin3e238_guard lin3e238_cross lin3e239_edge lin3e213_contact lin3e240_guard lin3e377_exit lin3e377_guard lin3e377_date lin3e214_end lin3e246_credit lin3e246_mass lin3e38_lvk lin3e239_band lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma end_cap q p d B : scales4 q p -> p4 q<=2*d ->
 Z.of_nat B<=p4 q -> endToken q p d B<=10*p4 (endHeight q p).
Proof.
 intros (P & Q) D M.
 pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (compare_p4 (S (S (S p))) q ltac:(lia)) as T. rewrite !fourS in T.
 assert (R:0<=trainOut q p d).
 { unfold trainOut. pose proof (trv_formula p (value q d)) as H.
   pose proof (base_range q) as U. assert (G:p4 p<=value q d+2) by (unfold value;lia).
   pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) G) as X.
   pose proof (Z.mul_le_mono_nonneg_l 1 (p4 p) (p4 p) ltac:(lia) ltac:(lia)).
   lia. }
 pose proof (mass_formula p) as Y.
 pose proof (compare_p4 q (p+q) ltac:(lia)) as F.
 unfold endToken,endHeight,endValue,dvValue. rewrite !fourS. lia.
Qed.
Lemma upper_both n u h :
 let ka:=level n in let q:=even4 ka in let p:=middleSize n in
 let D:=debt4 ka u h in let B:=mass4 ka u h in
 allows3 ka u -> 2*Z.of_nat h<=p4 q ->
 returnToken (branch n) q p D B<=10*p4 (shape n).
Proof.
 intros ka q p D B G H.
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 pose proof (small_mass ka u h K G H) as M.
 pose proof (band4 ka u h K G H) as (L & U).
 pose proof (reentry_scale n) as S0a. fold ka q p in S0a.
 unfold shape. fold ka q p. destruct (branch n).
 - exact (credit_upper q p D B S0a
     (wake_band q D ltac:(unfold scales4 in S0a;lia) L U) M).
 - exact (end_cap q p D B S0a L M).
Qed.

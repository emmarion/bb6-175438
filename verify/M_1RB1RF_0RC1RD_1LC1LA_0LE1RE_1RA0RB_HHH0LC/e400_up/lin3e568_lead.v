From L3 Require lin3e252_link lin3e27_geo lin3e304_many lin3e311_kappa lin3e39_inst lin3e514_deficit lin3e549_curve lin3e549_normal lin3e549_second lin3e550_first lin3e550_gain lin3e550_scale lin3e566_law lin3e567_exact lin3e568_boost lin3e568_ratio lin3e83_law lin3e92_crossz.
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
From L3 Require Import lin3e39_inst lin3e304_many lin3e549_second lin3e549_normal lin3e92_crossz lin3e83_law lin3e549_curve lin3e311_kappa lin3e550_scale lin3e550_gain lin3e566_law lin3e550_first.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lam3 lin3e302_pure.factor lamT kapT.
From L3 Require Import lin3e568_ratio lin3e568_boost lin3e567_exact lin3e252_link lin3e514_deficit.
Local Open Scope Z_scope.
Lemma growth_allowance t m :
 150*Z.of_nat t<=Z.of_nat m -> muL lam3^Z.of_nat t<=2^Z.of_nat m.
Proof.
 intro H. assert (B:0<=muL lam3<=2^150) by (unfold muL;pose proof high_scale;lia).
 transitivity ((2^150)^Z.of_nat t).
 - apply Z.pow_le_mono_l;lia.
 - rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
Theorem third_lead k x h m :
 (6<=k)%nat -> (4*h<=x)%nat -> (m<=h)%nat ->
 150*Z.of_nat (x-4*h)<=Z.of_nat m ->
 fitsThird k h m -> accepts k x.
Proof.
 intros K J B A F. unfold fitsThird,thirdPrice,thirdBase in F.
 rewrite lam4_eq in F.
 pose proof (ceiling_step k 1 K (next_constant k 0 ltac:(lia) (root_constant k K))) as D.
 assert (G:(2*h<=x/2 /\ x/2+2*h<=x)%nat).
 { pose proof (Nat.div_mod x 2 ltac:(lia)). pose proof (Nat.mod_upper_bound x 2 ltac:(lia)). lia. }
 exact (child_lead (upstairs k) lam3 (basePrice k) (threshold k 1) (threshold k 2)
   x (x/2) h m (proj1 high_scale) (base_positive k K) D G B (growth_allowance _ _ A) F).
Qed.
Theorem early_refusal k x h :
 (6<=k)%nat -> firstPrice k x -> (4*h<=x)%nat ->
 fitsThird k h (h/2) -> 1201*Z.of_nat h<300*Z.of_nat x.
Proof.
 intros K X H F.
 assert (U:Z.of_nat (h/2)<150*Z.of_nat (x-4*h)).
 { apply Z.lt_nge. intro N.
   exact (Nat.lt_irrefl x (proj1 (X x) (third_lead k x h (h/2) K H
     ltac:(pose proof (Nat.Div0.mul_div_le h 2);lia) N F))). }
 pose proof (Nat.div_mod h 2 ltac:(lia)). pose proof (Nat.mod_upper_bound h 2 ltac:(lia)). lia.
Qed.
Lemma far_price k x : (60<=k)%nat -> firstPrice k x -> 20000<Z.of_nat x.
Proof.
 intros K X. pose proof (proj1 (second_before_root k x ltac:(lia) X)) as R.
 pose proof (uK_l k ltac:(lia)) as Y. unfold uK in Y. rewrite pK_l in R.
 assert (A:10000000+6*Z.of_nat k<=23*4^Z.of_nat k).
 { clear - K. induction K as [|k K IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
 lia.
Qed.

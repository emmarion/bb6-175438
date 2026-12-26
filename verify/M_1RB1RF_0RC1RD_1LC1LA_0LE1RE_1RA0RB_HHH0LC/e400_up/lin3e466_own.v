From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e27_merge.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_sz lin3e39_sz.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3e340_fee lin3e105_skel lin3e345_rate lin3e344_train lin3e123_tg lin3e38_lvk.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma own_limits a p l e b :
 1000000<=a -> 0<=100*p<=a -> 3*l=4*a-1 -> 270*(a*a)<=e<=300*(a*a) ->
 0<=b -> 4*b<=a ->
 let g:=(128*a+1)*b+8*l+11*p+42+e in
 256*(a*a)<=g<2*(256*(a*a)).
Proof. intros. unfold g. nia. Qed.
Lemma own_band P b :
 RegA P -> Z.of_nat P mod 4=0 -> b mod 4=3 ->
 0<=b -> 4*b<=4^Z.of_nat P ->
 end_high P (Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true)).
Proof.
 intros R H I B J.
 pose proof (proj1 R) as U. pose proof (proj1 U) as W.
 pose proof (OGPE_R _ U) as D.
 pose proof (charge_mod _ R) as V.
 pose proof (own_limits _ (Z.of_nat P) _ _ b
   (lin3e38_sz.A_big _ U) (conj (Z.mul_nonneg_nonneg 100 (Z.of_nat P) ltac:(lia) (Nat2Z.is_nonneg P))
      (lin3e38_lvk.p4_lin P ltac:(lia))) (L_A _ U) (tighter _ U) B J) as F.
 assert (M:((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) mod 4=1)
   by (clear -H I D V;lia).
 assert (T:256*(4^Z.of_nat P*4^Z.of_nat P)=2^(4*Z.of_nat P+8)).
 { rewrite <- Z.pow_add_r by lia. change 256 with (2^8). change 4 with (2^2) at 1.
   rewrite <- Z.pow_mul_r,<-Z.pow_add_r by lia. f_equal. lia. }
 unfold end_high,inGZ,rN. rewrite T in F.
 replace (4*Z.of_nat P+9) with (4*Z.of_nat P+8+1) by lia.
 rewrite (Z.pow_add_r 2 _ 1) by lia. change (2^1) with 2. split;clear -M F D;lia.
Qed.

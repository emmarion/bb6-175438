From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e27_merge.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e38_sz lin3e39_sz lin3e229_hit.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3e340_fee lin3e105_skel lin3e345_rate lin3e344_train lin3e123_tg lin3e38_lvk.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cost_band a p l e b c g :
 1000000<=a -> 0<=100*p<=a -> 3*l=4*a-1 -> 270*(a*a)<=e<=300*(a*a) ->
 0<=b -> 0<=c -> 4*b<=a -> 4*c<=a ->
 g=(128*a+1)*b+e-24*l+23*p+46+4*c ->
 256*(a*a)<=g<2*(256*(a*a)).
Proof. intros. nia. Qed.
Lemma end_band P b c g :
 RegA P -> Z.of_nat P mod 4=0 -> b mod 4=3 ->
 0<=b -> 0<=c -> 4*b<=4^Z.of_nat P -> 4*c<=4^Z.of_nat P ->
 Z.of_N g=hitCost P b c -> end_high P g.
Proof.
 intros R H I B C J K G.
 pose proof (proj1 R) as U. pose proof (proj1 U) as W.
 unfold hitCost,tollL in G. rewrite (UK_R _ U) in G.
 pose proof (OGPE_R _ U) as D.
 pose proof (charge_mod _ R) as V.
 assert (Eq:Z.of_N g=(128*4^Z.of_nat P+1)*b+PEc (S P) (KR P) true-24*Z.of_N (LpN P)+23*Z.of_nat P+46+4*c).
 { rewrite G. clear -D U. assert (O:OGc (S P) (KR P) true = 8*Z.of_N (LpN P)+11*Z.of_nat P+42+PEc (S P) (KR P) true) by lia. rewrite O,(KR_R _ U). ring. }
 pose proof (cost_band _ (Z.of_nat P) _ _ b c (Z.of_N g)
   (lin3e38_sz.A_big _ U) (conj (Z.mul_nonneg_nonneg 100 (Z.of_nat P) ltac:(lia) (Nat2Z.is_nonneg P))
      (lin3e38_lvk.p4_lin P ltac:(lia))) (L_A _ U) (tighter _ U) B C J K Eq) as F.
 assert (M:Z.of_N g mod 4=1) by (clear -H I Eq V;lia).
 assert (T:256*(4^Z.of_nat P*4^Z.of_nat P)=2^(4*Z.of_nat P+8)).
 { rewrite <- Z.pow_add_r by lia. change 256 with (2^8). change 4 with (2^2) at 1.
   rewrite <- Z.pow_mul_r,<-Z.pow_add_r by lia. f_equal. lia. }
 unfold end_high,inGZ,rN. rewrite T in F.
 replace (4*Z.of_nat P+9) with (4*Z.of_nat P+8+1) by lia.
 rewrite (Z.pow_add_r 2 _ 1) by lia. change (2^1) with 2. split;clear -M F;lia.
Qed.

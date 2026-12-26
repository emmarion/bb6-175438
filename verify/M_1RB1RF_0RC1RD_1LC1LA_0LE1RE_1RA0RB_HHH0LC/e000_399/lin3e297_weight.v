From L3 Require lin3e16_child lin3e20_zone lin3e213_train lin3e216_room lin3e229_hit lin3e232_high lin3e233_middle lin3e237_value lin3e239_charge lin3e257_div lin3e274_return lin3e292_price lin3e38_lvk lin3e38_sz lin3e39_sz lin3e42_fast lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e213_train lin3e216_room lin3e229_hit lin3e239_charge lin3e38_sz lin3e38_lvk lin3e39_sz lin3e42_fast lin3e20_zone lin3e16_child lin3e237_value lin3e257_div lin3e274_return lin3e233_middle lin3e292_price.
Import ListNotations.
From L3 Require Import lin3e232_high lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR lin3e27_merge.PEc lin3e27_merge.OGc lin3e27_law.CD.
Lemma narrow_read P x g G :
 let q:=S (Pnx P) in
 RegA P -> 0<=hitValue P x (Z.of_N g) ->
 4*hitValue P x (Z.of_N g)<=p4 (2*S P+2) ->
 2*Z.of_N G<p4 q ->
 lin3e233_middle.middle q (reading P x g G).
Proof.
 intros q R H U V. pose proof (proj1 (proj1 R)) as L.
 unfold hitValue in H,U. pose proof (high_region _ _ ltac:(exact (Nat.le_trans 5 976 P ltac:(lia) L)) U) as M.
 pose proof (high_ceiling _ _ H) as D.
 unfold reading,price3,pc3,lin3e233_middle.middle. fold q in M,D |- *. rewrite fourS.
 pose proof (lin3e38_lvk.p4_lin q ltac:(unfold q,Pnx;lia)) as X. rewrite <-p4_eq in X. lia.
Qed.
Lemma weight_limit P x g G :
 let q:=S (Pnx P) in
 RegA P -> 4*x<=4^Z.of_nat P -> 0<=hitValue P x (Z.of_N g) ->
 2*Z.of_N G<p4 q ->
 Z.of_nat (weight P x g G)<=8*p4 q.
Proof.
 intros q [R _] U H D.
 pose proof (proj1 (exact_fees P x g)) as E. unfold yield3 in E.
 pose proof (next_scale P) as S0a. fold q in S0a.
 pose proof (compare_p4 (pc3 P+2) q ltac:(unfold q,Pnx,pc3;lia)) as W.
 rewrite p4_eq in W at 1. fold (FF (pc3 P)) in W.
 pose proof (proj2 (charge_limits P R)) as T.
 pose proof (OGPE_R _ R). pose proof (A_big _ R). pose proof (L_A _ R). pose proof (n_A _ R).
 unfold hitValue in H. unfold weight.
 rewrite p4_eq in S0a; set (a:=4^Z.of_nat P) in *;
   assert (M:1000000*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia);
   assert (B:128*a*x<=32*(a*a)) by
     (replace (128*a*x) with (32*a*(4*x)) by ring;rewrite (Z.mul_assoc 32 a a);apply Z.mul_le_mono_nonneg_l;lia);
   replace ((128*a+1)*x) with (128*a*x+x) in E by ring;unfold pc3 in *.
 lia.
Qed.

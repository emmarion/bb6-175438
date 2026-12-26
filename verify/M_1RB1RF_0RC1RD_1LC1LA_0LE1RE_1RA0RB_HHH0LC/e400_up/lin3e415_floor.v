From Coq Require Import Znumtheory Zpow_facts.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e39_sz.
Import ListNotations.
From L3 Require Import lin3e302_slope lin3e302_pure lin3e305_room lin3e305_poly lin3e311_factor lin3e42_fast.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma weight_floor l x V p k :
 2<=l -> 1<=x -> 1<=V -> 0<=p -> k<=V ->
 (lamNext l-1)*x+spread l*((l-1)*(64*x-18*p-17)+10*k)
 <=2^20*x^3*l^3*lamNext l^2*V.
Proof.
 intros L X H P K.
 pose proof (lamNext_ge l L) as A.
 destruct (spread_size _ L) as [B C].
 assert (F:l^4<=lamNext l).
 { unfold lamNext. replace (l^4) with ((l*l)^2) by ring.
   apply Z.pow_le_mono_l;unfold muL;nia. }
 set (M:=lamNext l) in *.
 assert (E:(l-1)*(64*x-18*p-17)+10*k<=74*l*x*V).
 { assert (l*x<=l*x*V) by nia. nia. }
 assert (G:spread l*((l-1)*(64*x-18*p-17)+10*k)<=2368*M*x*V).
 { eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[exact B|exact E]|].
   eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_r;[assert (0<l*x) by nia;nia|exact C]|].
   replace (32*l^3*(74*l*x*V)) with (2368*l^4*x*V) by ring.
   apply Z.mul_le_mono_nonneg_r;[lia|apply Z.mul_le_mono_nonneg_r;[lia|lia]]. }
 assert (J:(M-1)*x<=M*x*V) by
  (clear - A X H;replace (M*x*V) with (M*V*x) by ring;apply Z.mul_le_mono_nonneg_r;[lia|nia]).
 eapply Z.le_trans with (2369*M*x*V);[lia|].
 replace (2369*M*x*V) with (2369*x*1*M*V) by ring.
 clear - X L H A.
 apply Z.mul_le_mono_nonneg_r;[lia|].
 apply Z.mul_le_mono_nonneg.
 - rewrite Z.mul_1_r. lia.
 - apply Z.mul_le_mono_nonneg;[lia| |lia|apply (Z.pow_le_mono_r l 0);lia].
   apply Z.mul_le_mono_nonneg;[lia|lia|lia|].
   replace x with (x^1) at 1 by ring. apply Z.pow_le_mono_r;lia.
 - lia.
 - replace M with (M^1) at 1 by ring. apply Z.pow_le_mono_r;lia.
Qed.
Local Opaque factor lamNext.
Lemma link_floor P l k u r :
 RegA P -> 2<=l -> k<=vL l k u -> 1<=vL l k u ->
 vL (lamNext l) (kapLv l k P) r=factor P l*vL l k u ->
 4^Z.of_nat P<=r.
Proof.
 intros R L K V E.
 pose proof (kapLv_form l k P 0) as C. rewrite Z.mul_0_r,Z.add_0_r in C.
 rewrite <- (Z.sub_add_distr 0 4 (CONL P)),(cost_all P R) in C.
 replace (0-(18*Z.of_nat P+17-64*4^Z.of_nat P)) with
  (64*4^Z.of_nat P-18*Z.of_nat P-17) in C by ring. fold (spread l) in C.
 pose proof (weight_floor l (4^Z.of_nat P) (vL l k u) (Z.of_nat P) k L
   ltac:(apply (Z.pow_le_mono_r 4 0);lia) V ltac:(lia) K) as W.
 rewrite <-C in W.
 pose proof (Z.mul_le_mono_nonneg_r _ _ (vL l k u) ltac:(lia) (factor_floor P l L)) as A.
 rewrite <-E in A. unfold vL at 2 in A.
 apply Z.mul_le_mono_pos_l with (lamNext l-1);[pose proof (lamNext_ge _ L);lia|lia].
Qed.

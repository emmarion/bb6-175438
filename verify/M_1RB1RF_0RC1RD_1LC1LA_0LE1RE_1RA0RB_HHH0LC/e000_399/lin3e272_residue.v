From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_hcr lin3e38_sz lin3e38_lvl.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e267_law lin3e229_hit lin3e270_range.
Local Open Scope nat_scope.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma hit_mod_target P m b c d r T :
 RegSz P -> 0<m -> (exists u,4^Z.of_nat (S P)=u*m) ->
 (exists w, AP P-(r-3)=T+w*m) ->
 b mod m=r -> c mod m=r ->
 hitY P b c d mod m=(5*T+19) mod m.
Proof.
 intros R H [u E] [w W] B C.
 rewrite (lin3e38_sz.AP_R P R) in W. pose proof (pow4_L P) as D.
 rewrite E in D. rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 pose proof (Z.div_mod b m ltac:(lia)) as J.
 pose proof (Z.div_mod c m ltac:(lia)) as L. rewrite B in J. rewrite C in L.
 unfold hitY.
 replace (4^Z.of_nat P*(32+128*(d-b))) with ((8+32*(d-b))*(u*m)) by (rewrite <-E;ring).
 replace ((8+32*(d-b))*(u*m)-15*Z.of_nat P-26-b-4*c) with
   (5*T+19+((8+32*(d-b))*u-10*u+5*w-b/m-4*(c/m))*m).
 - rewrite Z_mod_plus_full. reflexivity.
 - rewrite !Z.mul_sub_distr_r,!Z.mul_add_distr_r.
   rewrite (Z.mul_comm m (b/m)) in J. rewrite (Z.mul_comm m (c/m)) in L.
   rewrite <-!Z.mul_assoc. lia.
Qed.
Local Opaque PL AP mZ target residue hitValue hitCost KR.
Theorem collision_residue ka i h b c d :
 (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> (h<=PL ka 2)%nat ->
 b mod mZ h=residue ka h i -> c mod mZ h=residue ka h i ->
 hitValue (sizeAt ka i) d (hitCost (sizeAt ka i) b c) mod mZ h=
 (5*target ka i+19) mod mZ h.
Proof.
 intros K J H B C.
 rewrite hit_closed by exact (regPL ka _ K).
 exact (hit_mod_target _ _ b c d _ _ (regPL ka _ K) (mZ_pos h)
   (window_multiple ka h i K H) (small_residue ka h i K J H) B C).
Qed.

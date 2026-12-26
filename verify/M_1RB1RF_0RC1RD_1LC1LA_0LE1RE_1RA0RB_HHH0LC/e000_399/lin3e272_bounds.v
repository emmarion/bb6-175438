From L3 Require lin3e251_deposit lin3e254_affine lin3e254_series lin3e257_exit lin3e271_full lin3e27_geo lin3e34_tr lin3e39_inst lin3e40_w4.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr lin3e27_geo lin3e39_inst lin3e40_w4.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e257_exit lin3e254_series lin3e254_affine lin3e251_deposit lin3e271_full.
Local Open Scope nat_scope.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma three_steps l k M b c e f :
 4<=l -> 0<=b -> c=l*b+k -> e=l*c+k -> f=l*e+k ->
 0<=vL l k b -> vL l k f<=vL l k M ->
 0<=b<=4*e-3*c /\ 0<=c<=M /\ 4*e-3*c<=M /\
 exitR l k e 1=4*e-3*c.
Proof.
 unfold vL. intros L B C E F U V.
 assert (A:b<=c) by nia.
 assert (D:c<=e) by nia.
 assert (G:4*e-3*c<=f) by nia.
 assert (H:f<=M) by nia.
 split;[lia|]. split;[lia|]. split;[lia|].
 unfold exitR,muL,vL. change (Z.of_nat 1) with 1. rewrite !Z.pow_1_r.
 replace ((l-1)*e+k) with (l*(e-c)) by nia.
 rewrite Z.mul_assoc, (Z.mul_comm (4*l-3) l),<-Z.mul_assoc.
 rewrite Z.mul_comm, Z.div_mul by lia.
 apply exact_quotient;[lia|]. nia.
Qed.
Definition fourth_out ka v := 4*shift4 ka 2 v-3*shift4 ka 1 v.
Local Opaque lin3e38_lvl.PL lin3e9_unit.KR lin3e9_inv.mZ lin3e9_unit.AP c4h kapT lin3e229_hit.hitValue lin3e229_hit.hitCost.
Lemma fourth_bounds ka v :
 series4 ka v 3 ->
 let c:=shift4 ka 1 v in let d:=fourth_out ka v in
 0<=v<=d /\ 0<=c /\ 4*c<=4^Z.of_nat (front4 ka) /\
 4*d<=4^Z.of_nat (front4 ka) /\
 exitR (lamT 2) (kapT ka 2) (shift4 ka 2 v) 1=d.
Proof.
 intros S0 c d.
 destruct (S0 0%nat ltac:(lia)) as ((_ & B & U) & _).
 assert (B0:0<=v) by (change (lo4K ka<=v) in B;unfold lo4K in B;lia).
 pose proof (proj2 (S0 3%nat ltac:(lia))) as V.
 unfold capS in V. cbn [length] in V. rewrite !Z.pow_0_r,!Z.mul_1_l in V.
 assert (L:4<=lamT 2) by (vm_compute;discriminate).
 destruct (three_steps (lamT 2) (kapT ka 2) (M4K ka) v c (shift4 ka 2 v) (shift4 ka 3 v) L B0
    eq_refl eq_refl eq_refl U V) as (A & [H J] & T & E).
 fold d in A,T,E.
 assert (M:4*M4K ka<=4^Z.of_nat (front4 ka)).
 { rewrite front_eq. unfold M4K. lia. }
 refine (conj A (conj H (conj _ (conj _ E)))).
 - exact (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ 4 ltac:(lia) J) M).
 - exact (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ 4 ltac:(lia) T) M).
Qed.

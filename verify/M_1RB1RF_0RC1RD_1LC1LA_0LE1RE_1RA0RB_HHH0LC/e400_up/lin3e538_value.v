From L3 Require lin3e20_zone lin3e35_hcr lin3e38_lvl lin3e38_sz lin3e40_w4 lin3e481_width lin3e508_dist lin3e514_deficit lin3e92_wok lin3e93_sweep lin3e9_inv lin3e9_unit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
From L3 Require Import lin3e508_dist lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e38_sz lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap.
From L3 Require Import lin3e93_sweep.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e514_deficit lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e223_place.upperP lin3e230_cost.thirdGap.
From L3 Require Import lin3e38_sz lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap.
From L3 Require Import lin3e40_w4 lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
From L3 Require Import lin3e481_width lin3e35_hcr lin3e38_lvl lin3e92_wok lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3.
From L3 Require Import lin3e40_w4 lin3e93_sweep.
Local Open Scope Z_scope.
Lemma top_value ka h x :
 (6<=ka)%nat -> (h<=Pnx (upstairs ka))%nat -> 4*Z.of_N x+20<p4 h ->
 let P:=Pnx (upstairs ka) in let c:=(-3*Z.of_nat P-9-Z.of_N x) mod mZ h in
 Z.to_N ((AP P+0-(c-3)) mod mZ h)=x.
Proof.
 intros K H X P c. fold P in H.
 pose proof (AP_R P (regPL ka 3 ltac:(lia))) as A.
 pose proof (pow4_L P) as D.
 assert (G:(mZ h|4^Z.of_nat (S P))) by (unfold mZ;apply pow_div92;lia).
 destruct G as [z G].
 replace (AP P+0-(c-3)) with (AP P+3-c) by ring.
 unfold c. rewrite Zminus_mod_idemp_r.
 replace (AP P+3-(-3*Z.of_nat P-9-Z.of_N x)) with (Z.of_N x+2*z*mZ h)
    by (ring_simplify;lia).
 rewrite Z.mod_add by (pose proof (mZ_pos h);lia).
 rewrite Z.mod_small;[apply N2Z.id|unfold mZ;rewrite <-p4_eq,quad_step;lia].
Qed.
Lemma top_debit ka h x :
 4*Z.of_N x+20<p4 h ->
 let P:=Pnx (upstairs ka) in let c:=(-3*Z.of_nat P-9-Z.of_N x) mod mZ h in
 Z.to_N ((D04K ka+4*c) mod 4^Z.of_nat (S (S h)))=
 (4^N.of_nat (S (S h))-(4*x+20))%N.
Proof.
 intros X P c. set (M:=4^Z.of_nat (S (S h))).
 assert (E:M=4*mZ h) by (unfold M,mZ;rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia;reflexivity).
 assert (U:M=16*p4 h) by (unfold M;rewrite <-p4_eq,!quad_step;ring).
 assert (V:Z.of_N (4*x+20)=4*Z.of_N x+20) by (rewrite N2Z.inj_add,N2Z.inj_mul;reflexivity).
 apply N2Z.inj. rewrite Z2N.id by (apply Z.mod_pos_bound;lia).
 rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite radix_Z,p4_eq;fold M;lia).
 rewrite radix_Z,p4_eq,V. fold M. unfold c,D04K. change (PL ka 3) with P.
 pose proof (mZ_pos h).
 rewrite E,<- (Z.mul_mod_distr_l _ _ 4) by lia. rewrite Zplus_mod_idemp_r. rewrite <-E.
 replace (12*Z.of_nat P+16+4*(-3*Z.of_nat P-9-Z.of_N x)) with
   (M-(4*Z.of_N x+20)+(-1)*M) by ring.
 rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

From L3 Require lin3e27_geo lin3e39_inst lin3e508_dist lin3e93_sweep lin3e9_inv.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e508_dist lin3e9_inv lin3e27_geo.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Lemma mass_div4 ka F1 F2 c s : (ka<=29)%nat -> (lam2^2 | c) -> (p4 23 | 15*s) -> (mZ (ka+9) | 15*(F1*(F2*(c*s)))).
Proof.
 intros K [q Q] [z Z0]. unfold mZ. rewrite <-p4_eq. replace (S (ka+9)) with (ka+10)%nat by lia.
 rewrite Q.
 assert (L2:lam2^2=1086683238481*p4 16) by reflexivity.
 assert (Q1:p4 39=p4 (29-ka)*p4 (ka+10)) by (rewrite <-quad_plus;f_equal;lia).
 assert (Q2:p4 39=p4 16*p4 23) by (rewrite <-quad_plus;reflexivity).
 rewrite L2. exists (F1*F2*q*1086683238481*p4 (29-ka)*z).
 transitivity (F1*F2*q*1086683238481*z*p4 39).
 - rewrite Q2. replace (15*(F1*(F2*(q*(1086683238481*p4 16)*s)))) with (F1*F2*q*1086683238481*p4 16*(15*s)) by ring.
   rewrite Z0. ring.
 - rewrite Q1. ring.
Qed.
Lemma four_coprime : rel_prime 4 (15*(lamT 2-1)).
Proof. apply Zgcd_1_rel_prime. vm_compute. reflexivity. Qed.
Local Opaque lin3e38_k2.kap2K lam3 kap3K.

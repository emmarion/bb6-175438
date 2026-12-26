From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e223_place lin3e92_inv.
Import ListNotations.
From L3 Require Import lin3e703_open lin3e35_kap lin3e713_pol lin3e713_cap lin3e224_balance lin3e224_guard lin3e38_sz lin3e38_l1c lin3e27_law lin3e710_exact lin3e93_sweep lin3e713_outer lin3i45_ascent lin3e449_law.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem wide_ceiling k i t :
 (3<=k)%nat -> wideLift k i t ->
 let x:=remT k i (2+t) in
 outputPsi k x+5*outputMass k x+60<=15*(64*p4 (upperP k)).
Proof.
 intros K H x. pose proof (wide_input k i t K H) as C.
 pose proof (input_delta _ _ _ K C) as D.
 pose proof (proj2 (proj2 (base_rem k i t K (proj1 C)))) as M.
 destruct H as (_ & _ & F). unfold wide_band in F.
 change (S (S (2+t))) with (2+S (S t))%nat in M. rewrite M in F.
 unfold outputPsi,outputMass,CD.
 rewrite p4_eq,raised_power,(FF_A k K).
 replace (Z.of_nat (2*PK k+3)) with (2*Z.of_nat (PK k)+3) by lia.
 apply enough_gap.
 - exact (lin3e38_sz.A_big _ (regP k K)).
 - pose proof (n_A _ (regP k K)). lia.
 - unfold x. pose proof (Z.pow_nonneg 4 (Z.of_nat (PK k)) ltac:(lia)). lia.
 - exact (merge_cap k K).
 - fold x in D. lia.
Qed.
Theorem wide_cap k q :
 (3<=k)%nat -> wideLift k (20+8*(q+2)) (3+2*(q+2)) ->
 Z.of_N (externalGap k q)<=64*p4 (upperP k).
Proof.
 intros K H.
 pose proof (wide_ceiling k _ _ K H) as X. cbv zeta in X.
 replace (20+8*(q+2))%nat with (20+8*S q+8)%nat in X by lia.
 replace (3+2*(q+2))%nat with (S (S (3+2*S q))) in X by lia.
 unfold externalGap. fold (tokenPrice k q) in X.
 set (T:=tokenPrice k q) in *.
 assert (P:0<=p4 (upperP k)) by (rewrite p4_eq;apply Z.pow_nonneg;lia).
 assert (Dv:T/15<=64*p4 (upperP k)-4) by (apply Z.div_le_upper_bound;lia).
 assert (Mx:Z.of_N (Z.to_N (4+T/15))<=Z.max 0 (4+T/15)) by (destruct (4+T/15);cbn;lia).
 lia.
Qed.

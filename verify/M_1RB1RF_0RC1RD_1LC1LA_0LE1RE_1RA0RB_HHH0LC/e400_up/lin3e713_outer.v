From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e223_place lin3e92_inv.
Import ListNotations.
From L3 Require Import lin3e222_pair lin3e222_guard lin3e702_case lin3e703_open lin3e35_kap lin3e703_ascent lin3e713_pol lin3e713_cap lin3e224_balance lin3e37_lean lin3e224_guard lin3e38_sz lin3e38_l1c lin3e701_range lin3e27_law lin3e710_exact lin3e710_rear lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque PK remT.
Lemma input_delta k i t :
 (3<=k)%nat -> carryGates k i t ->
 0<=deltaIn k (remT k i (2+t))+PE8K k.
Proof.
 intros K [H [Y _]].
 destruct (base_rem k i t K H) as (B & C & D).
 destruct H as (_ & (T & _) & U).
 pose proof (computed_gap k i t K T U) as W. unfold cycleGap in W.
 unfold childTest in Y. rewrite W,B,C,D in Y. exact Y.
Qed.
Theorem price_ceiling k i t :
 (3<=k)%nat -> canLift k i t ->
 let x:=remT k i (2+t) in
 outputPsi k x+5*outputMass k x+60<=15*(64*p4 (upperP k)).
Proof.
 intros K H x. pose proof (carry_input k i t K H) as C.
 pose proof (input_delta _ _ _ K C) as D.
 pose proof (proj2 (proj2 (base_rem k i t K (proj1 C)))) as M.
 destruct H as (_ & _ & _ & F). unfold lin3e701_range.deficit in F.
 change (S (S (2+t))) with (2+S (S t))%nat in M. rewrite M in F.
 unfold outputPsi,outputMass,CD.
 rewrite p4_eq,raised_power,(FF_A k K).
 replace (Z.of_nat (2*PK k+3)) with (2*Z.of_nat (PK k)+3) by lia.
 apply enough_gap.
 - exact (lin3e38_sz.A_big _ (regP k K)).
 - pose proof (n_A _ (regP k K)). lia.
 - unfold x. lia.
 - exact (merge_cap k K).
 - fold x in D. lia.
Qed.
Theorem external_cap k q :
 (7<=k)%nat -> lowerBand k q -> exactHead k q ->
 Z.of_N (externalGap k q)<=64*p4 (upperP k).
Proof.
 intros K H (_ & (_ & E) & _).
 pose proof (price_ceiling k _ _ ltac:(lia) (chooses_lift k q K H)) as X.
 replace (20+8*(q+2))%nat with (20+8*S q+8)%nat in X by lia.
 replace (3+2*(q+2))%nat with (S (S (3+2*S q))) in X by lia.
 unfold tokenPrice in E. lia.
Qed.

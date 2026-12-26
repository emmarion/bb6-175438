From Coq Require Import Znumtheory Zpow_facts.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_fresh lin3e236_deposit lin3e252_amount lin3e252_poly lin3e252_formula lin3e252_range lin3e40_l3 lin3e39_inst lin3e243_affine lin3e243_range lin3e244_cap.
Import ListNotations.
From L3 Require Import lin3e252_class lin3e38_lvl lin3e252_last.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma mu_power4 m :
 muL lam3 ^ Z.of_nat m <= lam3 ^ Z.of_nat (2*m).
Proof.
 rewrite Nat2Z.inj_mul,Z.pow_mul_r by lia.
 apply Z.pow_le_mono_l. unfold muL. rewrite lam3_num. lia.
Qed.
Lemma reserve4 A k x M :
 0<=x -> 1<=k -> M<=A -> lam3^10*vL lam3 k x<=vL lam3 k M ->
 2^1100*vL lam3 k x<=A.
Proof.
 unfold vL. rewrite lam3_num. lia.
Qed.
Lemma last4_small ka r h n x xs y :
 let m:=length xs in
 (3<=ka)%nat -> series3 ka r h -> (10+2*m+n<=h)%nat ->
 aligned3 ka (shift3 ka (S m+n) r) (freshL (x::xs) y) ->
 tiny4 ka (last (x::xs) 0).
Proof.
 intros m K F L J. pose proof (last4_eq _ _ _ _ _ _ J) as E. fold m in E.
 destruct J as (((_ & Bounds & _ & _) & _) & _).
 set (a:=last (x::xs) 0) in *.
 assert (A:0<=a).
 { change (Forall (fun r=>lo3K ka<=r<=M3K ka) (x::xs)) in Bounds.
   rewrite Forall_forall in Bounds.
   assert (I:In a (x::xs)).
   { unfold a. clear. revert x. induction xs as [|b xs IH];intro x;[left;reflexivity|right;apply IH]. }
   specialize (Bounds a I). unfold lo3K in Bounds. lia. }
 pose proof (kap3_positive _ K) as B. split;[exact A|]. split;[exact B|].
 apply (reserve4 _ _ _ (M3K ka) A B).
 { unfold M3K. change (PL ka 2) with (front3 ka).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (front3 ka)) ltac:(lia)). lia. }
 pose proof (proj2 (F _ L)) as C. unfold capS in C. cbn [length] in C.
 change (Z.of_nat 0) with 0 in C. rewrite !Z.pow_0_r,!Z.mul_1_l in C.
 replace (10+2*m+n)%nat with (10+(2*m+n))%nat in C by lia.
 rewrite (shift_add ka (2*m+n) 10 r),(shift_add ka n (2*m) r) in C.
 rewrite E. eapply Z.le_trans;[|exact C].
 apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;pose proof lam3_ge;lia|].
 apply Z.mul_le_mono_nonneg_r;[exact (proj2 (proj2 (proj1 (F n ltac:(lia)))))|].
 apply mu_power4.
Qed.
Theorem saved4_guard ka r h u rs y :
 (3<=ka)%nat -> rs<>[] -> series3 ka r h ->
 (10+length rs+u<=h)%nat -> (length rs<=u)%nat ->
 2*Z.of_nat (ka+9)+2<=32*Z.of_nat (u-length rs) ->
 aligned3 ka (shift3 ka u r) (freshL rs y) ->
 allows4 ka (budget4 ka (last rs 0)).
Proof.
 intros K R F L D B A.
 destruct rs as [|x xs];[contradiction|].
 set (n:=(u-length (x::xs))%nat) in *.
 replace u with (S (length xs)+n)%nat in A by (unfold n;cbn [length] in *;lia).
 apply guard4;[exact K| |exact (fourth_digit _ _ _ _ _ _ _ A B)].
 exact (last4_small ka r h n x xs y K F ltac:(cbv zeta;unfold n;cbn [length] in L,D |- *;lia) A).
Qed.

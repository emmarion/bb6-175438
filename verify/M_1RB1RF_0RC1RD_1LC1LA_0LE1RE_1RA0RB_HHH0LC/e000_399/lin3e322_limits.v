From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e38_sz lin3e227_upper lin3e9_unit.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma p4_large n : (10<=n)%nat -> 100000*Z.of_nat n<=4^Z.of_nat n.
Proof.
 intro H. induction H as [|n H IH].
 - vm_compute. discriminate.
 - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Definition gates_ok l k x M A T :=
 249*l*x<=1000*vL l k M /\
 1000*vL l k M<900*l*x /\
 4000*l*x<=1000*vL l k A /\
 1000*vL l k T<=15000*l*x.
Lemma gate_bounds l k x M A T :
 10000<=l -> 0<x -> 0<=k -> 2*k<=l*x ->
 2495*x<=10000*M -> 4*M<=x -> 7*x<=A -> T<=11*x ->
 gates_ok l k x M A T.
Proof.
 intros. unfold gates_ok,vL. repeat split;nia.
Qed.
Lemma gates_regular P l k :
 RegSz P -> 10000<=l -> 0<=k -> 2*k<=l*4^Z.of_nat P ->
 gates_ok l k (4^Z.of_nat P) ((4^Z.of_nat P-(12*Z.of_nat P+16))/4) (AP P) (tollL P).
Proof.
 intros R L K H. pose proof (proj1 R) as G.
 pose proof (p4_large P ltac:(lia)). pose proof (L_A P R).
 unfold tollL. rewrite (AP_R P R),(UK_R P R). apply gate_bounds;lia.
Qed.

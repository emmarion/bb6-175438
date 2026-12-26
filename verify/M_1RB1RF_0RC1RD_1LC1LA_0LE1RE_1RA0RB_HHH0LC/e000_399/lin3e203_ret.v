From BusyCoq Require BB62 Helper.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3d25_train lin3e17_any lin3e51_wake.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e93_sweep lin3e136_gap lin3e203_train lin3e126_dv.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition power q := (4^Z.of_nat (q+3))%Z.
Lemma covers q W V g : 2<=q -> active q W V -> (power q<=Z.of_nat g)%Z ->
 12*q<=g /\ (0<=gdead q (V-Z.of_nat g))%Z.
Proof.
 intros H (L & E) A.
 pose proof (Ew_ub W) as B. rewrite L,E in B.
 pose proof (lin3k_phi.Lp_Z (q-1)) as K. replace (S (q-1)) with q in K by lia.
 assert (D:(1+3*Z.of_nat q<=4^Z.of_nat q)%Z).
 { clear. induction q;[cbn;lia|]. rewrite p4S,Nat2Z.inj_succ. lia. }
 unfold power in A. rewrite Nat2Z.inj_add,Z.pow_add_r in A by lia.
 change (4^Z.of_nat 3)%Z with 64%Z in A.
 unfold gdead. rewrite p4_eq. rewrite p4S in B |- *. lia.
Qed.
Definition remains q V g := Z.to_nat (gdead q (V-Z.of_nat g)).
Definition end_train q h r :=
 [S0]^^(6*Lp (q-1)) *> trainR (dts (q-1)) (Dv *> [S0]^^h *> r).

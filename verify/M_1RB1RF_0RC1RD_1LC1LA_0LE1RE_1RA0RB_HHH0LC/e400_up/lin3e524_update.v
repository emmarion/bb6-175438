From L3 Require lin3e257_exit lin3e27_geo lin3e39_link lin3e523_paid.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e257_exit.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e39_link.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
From L3 Require Import lin3e257_exit lin3e523_paid.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma exit_mass l k r q j :
 2<=l -> (j<=q)%nat ->
 let r1:=Nat.iter q (scG l k) r in
 vL l k (exitR l k r1 j)=muL l^Z.of_nat j*vL l k (Nat.iter (q-j) (scG l k) r).
Proof.
 intros L J r1.
 assert (V:vL l k r1=l^Z.of_nat j*vL l k (Nat.iter (q-j) (scG l k) r)).
 { unfold r1. rewrite !scaled_mass,Z.mul_assoc,<-Z.pow_add_r by lia. f_equal. f_equal. lia. }
 unfold exitR. rewrite V.
 rewrite Z.mul_comm,<-Z.mul_assoc,(Z.mul_comm (l^Z.of_nat j)),Z.div_mul
   by (apply Z.pow_nonzero;lia).
 set (x:=Nat.iter (q-j) (scG l k) r).
 assert (A:forall i, vL l k (Nat.iter i (reG l k) x)=muL l^Z.of_nat i*vL l k x).
 { intro i. induction i as [|i IH].
   - change (muL l^Z.of_nat 0) with 1. rewrite Z.mul_1_l. reflexivity.
   - change (Nat.iter (S i) (reG l k) x) with (reG l k (Nat.iter i (reG l k) x)).
     rewrite vL_reG,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. }
 rewrite (Z.mul_comm (vL l k x)),<-A.
 unfold vL. rewrite Z.add_simpl_r,(Z.mul_comm (l-1) (Nat.iter _ _ _)),Z.div_mul by lia. ring.
Qed.

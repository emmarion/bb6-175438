From L3 Require lin3e27_geo lin3e39_inst lin3e40_w4 lin3e9_inv lin3h36_four lin3h41_class.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e9_inv lin3e27_geo.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h41_class lin3h36_four.
Local Open Scope Z_scope.
Lemma alg5 (f cf f1 f2 c0 s:Z) : f*(cf*(f1*(f2*(c0*s))))=(f*(cf*(f1*f2))*c0)*s.
Proof. ring. Qed.
Lemma alg6 (c f X:Z) : c*(f*X)=f*(c*X).
Proof. ring. Qed.
Lemma lam2_sixteen : (4^16 | lam2^2).
Proof. exists (1042441^2). reflexivity. Qed.
Lemma lam_low i : 4<=lamT i.
Proof. destruct (lam_four i) as [q E]. pose proof (lin3e40_w4.lamT_ge i). lia. Qed.
Lemma unit_div ka j f cf c0 : (6<=ka)%nat -> (S j<=39)%nat -> (lam2^2 | c0) ->
 (mZ j | 15*(f*(cf*W4 ka c0))).
Proof.
 intros K J D. unfold W4. rewrite (alg5 f cf _ _ c0 _).
 apply (seed_aligned ka j 16 _ K ltac:(lia)).
 apply Z.divide_mul_r. exact (Z.divide_trans _ _ _ lam2_sixteen D).
Qed.

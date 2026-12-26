From BusyCoq Require BB62 Helper.
From L3 Require lin3d25_window lin3d32_climb lin3e0_fastphi lin3m2_rcfg lin3s13_konst lin3s9_uo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3k_phi lin3b1_jump lin3d25_comp lin3d25_train lin3d26_debris lin3d28_dd lin3b2_rle lin3e25_sim.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Module KO := lin3s13_konst.
Local Open Scope Z_scope.
Lemma Uo_eq P : lin3s9_uo.UoQ P = Uout P.
Proof. rewrite lin3s9_uo.UoQ_eq. apply lin3d25_window.UoN_eq. Qed.
Lemma Kt_eq P : KO.KturnF13 P = Kturn P.
Proof. rewrite KO.KturnF13_eq. apply lin3m2_rcfg.KturnF_eq. Qed.
Local Close Scope Z_scope.
Local Open Scope N_scope.
Fixpoint lN_eqb (a b : list N) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => (N.eqb x y && lN_eqb a' b')%bool
  | _, _ => false
  end.
Lemma lN_eqb_true a : forall b, lN_eqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. apply N.eqb_eq in H1. rewrite H1, (IH _ H2). reflexivity.
Qed.
Lemma LpF_nat P : N.to_nat (lin3e0_fastphi.LpF P) = Lp P.
Proof. rewrite lin3e0_fastphi.LpF_eq, LpN_eq. lia. Qed.
Lemma far_den p Fb X :
  den (trN (hcN p) (DdR ++ (S0, Fb) :: X)) 0inf = trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat Fb) *> den X 0inf).
Proof. rewrite trN_den, hcN_eq, DdR_den. reflexivity. Qed.
Lemma ls_two l (a b : nat) K T : ls l ((a :: b :: K) ++ T) = ls (ls l (K ++ T)) [a; b].
Proof. exact (ls_app' l [a; b] (K ++ T)). Qed.
Local Open Scope Z_scope.

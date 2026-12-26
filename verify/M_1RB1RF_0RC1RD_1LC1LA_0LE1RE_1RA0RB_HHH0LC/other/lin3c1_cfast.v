From L3 Require lin3d25_window lin3e0_fastphi lin3s4_traing lin3s5_vdesc.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3b1_jump lin3m2_rcfg.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition UoN2 (P : nat) : Z :=
  Z.of_N (lin3s5_vdesc.usedWQ (FO P t1) (2 * lin3e0_fastphi.LpF P - 2) (2 * lin3e0_fastphi.LpF P - 2)).
Lemma UoN2_eq P : UoN2 P = lin3d25_window.UoN P.
Proof.
  unfold UoN2, lin3d25_window.UoN. rewrite lin3s5_vdesc.usedWQ_eq, lin3s4_traing.usedW_eq, lin3e0_fastphi.LpF_eq.
  reflexivity.
Qed.
Fixpoint MdeathN2 (q : nat) (n : N) : list N :=
  match q with
  | O => []
  | S O => [(3 + (3 * (2 * lin3e0_fastphi.LpF 1 - 2) + n))%N]
  | S (S p as q') => (3 + (3 * (2 * lin3e0_fastphi.LpF q - 2) + n))%N :: MdeathN2 q' 2
  end.
Lemma MdeathN2_eq q : forall n, MdeathN2 q n = MdeathN q n.
Proof.
  induction q as [|q IH]; intro n; [reflexivity|]. destruct q as [|p].
  - cbn [MdeathN2 MdeathN]. rewrite lin3e0_fastphi.LpF_eq. reflexivity.
  - change (MdeathN2 (S (S p)) n) with ((3 + (3 * (2 * lin3e0_fastphi.LpF (S (S p)) - 2) + n))%N :: MdeathN2 (S p) 2).
    change (MdeathN (S (S p)) n) with ((3 + (3 * (2 * LpN (S (S p)) - 2) + n))%N :: MdeathN (S p) 2).
    rewrite IH, lin3e0_fastphi.LpF_eq. reflexivity.
Qed.

From BusyCoq Require BB62 Helper.
From L3 Require lin3e0_fastphi lin3e12_place.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Fixpoint dtsN (p : nat) : list N := match p with O => [] | S p' => 6 * lin3e0_fastphi.LpF p' :: dtsN p' end.
Lemma dtsN_length p : length (dtsN p) = p.
Proof. induction p as [|p IH]; [reflexivity|]. cbn [dtsN length]. rewrite IH. reflexivity. Qed.
Lemma dts_train P r : (1 <= P)%nat ->
  trainR (lin3e12_place.dtr P) (mk6 *> [S0]^^6 *> r) = trainR (map N.to_nat (dtsN P)) r.
Proof.
  intro HP. destruct P as [|P]; [lia|]. clear HP. induction P as [|p IH].
  - reflexivity.
  - rewrite lin3e12_place.dtr_S. cbn [dtsN map trainR]. rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
    replace (N.to_nat (6 * N.of_nat (Lp (S p)))) with (6 * Lp (S p))%nat by lia. rewrite IH. reflexivity.
Qed.

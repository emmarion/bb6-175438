From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3c3_marker lin3d25_train lin3d27_death lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_unit2 lin3e12_inv2.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Fixpoint trRuns (Hs : list nat) (Rr : list run) : list run :=
  match Hs with
  | [] => Rr
  | H :: Hs' => (S1, 6%N) :: (S0, N.of_nat H) :: trRuns Hs' Rr
  end.
Definition endRuns (g : N) (Rt : list run) : list run :=
  [(S1, 6%N); (S0, 6%N); (S1, 12%N); (S0, 1%N); (S1, 2%N); (S0, g)] ++ Rt.
Lemma trRuns_den Hs Rr r : den (trRuns Hs Rr) r = trainR Hs (den Rr r).
Proof.
  induction Hs as [|H Hs IH]; [reflexivity|]. cbn [trRuns den trainR]. rewrite IH, Nat2N.id. reflexivity.
Qed.
Lemma endRuns_den g Rt r : den (endRuns g Rt) r = mk6 *> [S0]^^6 *> Ddeath *> [S0]^^(N.to_nat g) *> den Rt r.
Proof. reflexivity. Qed.
Lemma btoks_N Bs : map N.to_nat (btoksN Bs) = btoks Bs.
Proof. induction Bs as [|X Bs IH]; [reflexivity|]. cbn [btoksN btoks flat_map app map]. fold (btoksN Bs) (btoks Bs). rewrite IH. reflexivity. Qed.
Lemma crossSt_ge P : forall Gs s n G, Forall (fun X => (2 <= X)%N) (fst (fst (fst (crossSt P s n G Gs)))).
Proof.
  induction Gs as [|G2 Gs IH]; intros s n G; cbn [crossSt]; [constructor|]. cbv zeta.
  specialize (IH (exS P (G - bOf (S P) s)) (exN P (G - bOf (S P) s)) (G2 - 4)%N).
  destruct (crossSt P (exS P (G - bOf (S P) s)) (exN P (G - bOf (S P) s)) (G2 - 4) Gs) as [[[Bs s'] n'] Ge].
  cbn [fst] in *. apply Forall_app. split; [exact IH|]. constructor; [lia|constructor].
Qed.
Lemma crossSt2_ge P : forall Gs s n G, Forall (fun X => (2 <= X)%N) (fst (fst (fst (crossSt2 P s n G Gs)))).
Proof.
  induction Gs as [|G2 Gs IH]; intros s n G; cbn [crossSt2]; [constructor|]. cbv zeta.
  specialize (IH (exS2 P (G - bOf (S P) s)) (exN2 P (G - bOf (S P) s)) (G2 - 100)%N).
  destruct (crossSt2 P (exS2 P (G - bOf (S P) s)) (exN2 P (G - bOf (S P) s)) (G2 - 100) Gs) as [[[Bs s'] n'] Ge].
  cbn [fst] in *. apply Forall_app. split; [exact IH|]. constructor; [lia|constructor].
Qed.

From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition btoksN (Bs : list N) : list N := flat_map (fun X => [2%N; X]) Bs.
Fixpoint gapsR (Bs : list N) (v : side) : side :=
  match Bs with
  | [] => v
  | X :: Bs' => gapsR Bs' ([S0]^^(N.to_nat (X - 2)) *> [S1]^^6 *> v)
  end.
Lemma gapsR_app A : forall B v, gapsR (A ++ B) v = gapsR B (gapsR A v).
Proof. induction A as [|X A IH]; intros B v; [reflexivity|]. cbn [app gapsR]. apply IH. Qed.
Lemma gapsR_trail Xs : forall X0 v,
  gapsR (rev (X0 :: Xs)) v = [S0]^^(N.to_nat (X0 - 2)) *> trailR (map (fun X => (X - 2)%N) Xs) ([S1]^^6 *> v).
Proof.
  induction Xs as [|X1 Xs IH]; intros X0 v.
  - reflexivity.
  - change (rev (X0 :: X1 :: Xs)) with (rev (X1 :: Xs) ++ [X0]). rewrite gapsR_app, IH. cbn [gapsR map trailR].
    reflexivity.
Qed.

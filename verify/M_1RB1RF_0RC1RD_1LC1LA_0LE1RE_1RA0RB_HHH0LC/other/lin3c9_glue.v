From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3c2_coll.
From Coq Require Import List Arith Lia.
Import ListNotations.
Local Open Scope nat_scope.
Lemma ls_app l A B : ls l (A ++ B) = ls (ls l B) A.
Proof. induction A as [|t A IH]; cbn [app ls]; [reflexivity | rewrite IH; reflexivity]. Qed.
Lemma base_ls l n : base l n = ls l [0; n].
Proof. reflexivity. Qed.
Definition c7toks (k : c7) (s : nat) : list nat :=
  match k with
  | c7_e0 => [2;2;s] | c7_e1 => [3;2;s] | c7_e2 => [2;3;S s] | c7_e3 => [3;3;S s]
  | c7_1_1 => [3;0;2;s] | c7_1_3 => [3;0;3;S s]
  | c7_11_2 => [6;2;s] | c7_11_3 => [7;2;s] | c7_011_2 => [7;2;s] | c7_011_3 => [8;2;s]
  | c7_0011_2 => [6;3;S s] | c7_0011_3 => [7;3;S s]
  end.
Lemma c7P_ls k L s : L <* [S1]^^s <* rev (c7P k) = ls L (c7toks k s).
Proof. destruct k; reflexivity. Qed.

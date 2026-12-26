From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3c3_marker lin3d25_train lin3d43_lev0.
From Coq Require Import List Arith Lia ZArith NArith.
Import ListNotations.
Local Open Scope nat_scope.
Fixpoint trainL (Hs : list nat) : list Sym := match Hs with [] => [] | h :: Hs' => mk6 ++ [S0]^^h ++ trainL Hs' end.
Lemma trainR_L Hs r : trainR Hs r = trainL Hs *> r.
Proof. induction Hs as [|h Hs IH]; [reflexivity|]. cbn [trainR trainL]. rewrite IH, !Str_app_assoc. reflexivity. Qed.
Fixpoint sum6N (L : list N) : N := match L with [] => 0%N | x :: L' => (6 + x + sum6N L')%N end.
Lemma len_trainL L : length (trainL (map N.to_nat L)) = N.to_nat (sum6N L).
Proof.
  induction L as [|x L IH]; [reflexivity|].
  change (trainL (map N.to_nat (x :: L))) with (mk6 ++ [S0]^^(N.to_nat x) ++ trainL (map N.to_nat L)).
  rewrite !length_app, lpow_len. change (@length Sym) with (@length sym) in *. rewrite IH.
  cbn [sum6N]. rewrite !N2Nat.inj_add. reflexivity.
Qed.

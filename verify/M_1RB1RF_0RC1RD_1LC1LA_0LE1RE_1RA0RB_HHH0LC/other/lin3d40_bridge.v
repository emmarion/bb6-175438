From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3d25_train lin3d28_dd lin3d32_climb.
From Coq Require Import List Arith Lia ZArith NArith.
Import ListNotations.
Local Open Scope nat_scope.
Definition hcN (q : nat) : list N := map (fun k => 6 * LpN k)%N (rev (seq 0 (S q))).
Lemma hc_N q : hc q = map N.to_nat (hcN q).
Proof.
  unfold hcN. induction q as [|q IH].
  - reflexivity.
  - rewrite seq_S, rev_app_distr. cbn [rev app map hc]. rewrite IH. f_equal.
    rewrite N2Nat.inj_mul, LpN_eq, Nat2N.id. reflexivity.
Qed.
Fixpoint mruns (Hs : list N) : list run := match Hs with [] => [] | h :: Hs' => (S1, 6%N) :: (S0, h) :: mruns Hs' end.
Lemma den_mruns Hs L r : den (mruns Hs ++ L) r = trainR (map N.to_nat Hs) (den L r).
Proof. induction Hs as [|h Hs IH]; [reflexivity|]. cbn [mruns app den map trainR]. rewrite IH. reflexivity. Qed.
Lemma den_cons1 b n L r : den ((b, n) :: L) r = [b]^^(N.to_nat n) *> den L r.
Proof. reflexivity. Qed.
Lemma den_Dd r : den [(S1, 12%N); (S0, 1%N); (S1, 2%N)] r = Dd *> r.
Proof. reflexivity. Qed.

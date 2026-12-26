From BusyCoq Require Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3s_frame.
From Coq Require Import List Arith Lia Bool ZArith.
Import ListNotations.
Lemma c_shed : forall l r,
  l <* <[0;0] {{C}}> [1;0;0;1;1;1;1;1;1;0;1;1;1] *> r -[tm]->*
  l <* <[1;1;1;0;1;1;0;1;1;0;0;1;1;1;0] {{B}}> r.
Proof. intros l r. es' & l r. Qed.
Definition shed_base l0 n := l0 <* [1]^^(3 + n) <* [0;1;1;0].
Theorem shed_mid l0 n Y r :
  cfgr l0 n (T1 :: T0 :: T1 :: Y) r -[tm]->+ CBr (base (shed_base l0 n) 2) [3] Y r.
Proof.
  apply evstep_progress.
  - unfold cfgr, CHr, CBr, base, shed_base. cbn [rs rc ls].
    change (3 + n) with (S (S (S n))).
    pose proof (c_shed (l0 <* [1]^^n) (rs Y r)) as H.
    cbn [lpow app Str_app] in H |- *. exact H.
  - unfold cfgr, CHr, CBr. intro E. inversion E.
Qed.

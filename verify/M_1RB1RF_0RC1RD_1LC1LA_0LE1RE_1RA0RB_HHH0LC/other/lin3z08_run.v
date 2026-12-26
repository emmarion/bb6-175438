From BusyCoq Require TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3r_rules lin3s14_ltape lin3e11_left lin3c7_eng2.
From Coq Require Import List Arith NArith Bool.
Import ListNotations.
Fixpoint runL (sc : list N) (x : lscfg) : lscfg :=
  match sc with [] => x | j :: sc' => match entS8 j x with Some (y, _) => runL sc' y | None => x end end.
Theorem runL_ok sc : forall x, sdenL x -[tm]->* sdenL (runL sc x).
Proof.
  induction sc as [|j sc IH]; intro x; cbn [runL]; [apply evstep_refl|].
  destruct (entS8 j x) as [[y k]|] eqn:E; [|apply evstep_refl].
  exact (evstep_trans _ _ _ _ (LB_ev _ _ _ (entS8_sound j _ _ _ E)) (IH y)).
Qed.

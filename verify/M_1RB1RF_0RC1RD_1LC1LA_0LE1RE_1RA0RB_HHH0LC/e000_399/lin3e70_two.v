From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3e23_seq lin3e56_memo lin3e67_step lin3e67_lock lin3e70_step.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition Real (m0 : nat) (l : Lv) : Prop := lvSt l /\ NumL l /\ LockedL m0 l /\ lNA l <= WB (lp l).
Lemma next_NAE m l : lNA (nextE m l) <= WB (lp (nextE m l)).
Proof. unfold nextE. cbn [lNA lp]. lia. Qed.
Theorem stepE_R m0 w l : Real m0 l -> evenC (S m0) w l = true -> LCIE l = true -> Real (S m0) (nextE (S m0) l).
Proof.
  intros (HS & HN & HL & _) HB HI.
  destruct (stepEL m0 w l HS HN HL HB HI) as (S1 & N1 & L1).
  split; [exact S1|]. split; [exact N1|]. split; [exact L1 | apply next_NAE].
Qed.

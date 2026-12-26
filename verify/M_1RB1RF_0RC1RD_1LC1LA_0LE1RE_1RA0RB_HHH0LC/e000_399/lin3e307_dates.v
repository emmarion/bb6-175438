From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e263_age lin3e263_period lin3e281_clock lin3e283_age lin3e283_scheme lin3e284_shelf lin3e284_period.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cycle_at b m k := 16*b+k*cycle_length m.
Lemma cycle_at_due b m k : cycle_at b m (S k)=due m b k+1.
Proof.
 unfold cycle_at,due,request_time,firstTime,cycle_length. rewrite Nat.mul_succ_l.
 pose proof (Nat.pow_nonzero 4 (S (S m)) ltac:(lia)). lia.
Qed.
Lemma shift_schedule ds ss Q top mode n j k :
 length ds=S n -> scheduled ds ss (Stamp mode n j) Q top ->
 scheduled ds ss (Stamp mode n k) Q top.
Proof.
 revert ds ss Q mode. induction n as [|n IH];intros [|d ds] [|s t] Q mode L H;
   try discriminate;try contradiction.
 - destruct ds;[exact H|discriminate].
 - destruct ds as [|e ds];[discriminate|].
   split;[exact (proj1 H)|].
   specialize (IH (e::ds) t (upperTime mode Q) (older mode) (Nat.succ_inj _ _ L)).
   rewrite age_lower. destruct H as [_ H]. rewrite age_lower in H. exact (IH H).
Qed.

From BusyCoq Require BB62.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e259_index.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e283_age lin3e283_request lin3e284_period lin3e285_index.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint on_time n z Q :=
 match n with
 | 0=>clockAt Q=0 /\ source (over z)=created /\ age z (Q+4)=1
 | S k=>ready_date z Q /\ on_time k (over z) (age z Q)
 end.
Lemma created_dates m :
 on_time m (Stamp created m 1) (4^(S m)).
Proof.
 induction m as [|m IH];[repeat split;reflexivity|].
 replace (4^S (S m)) with (4^S m*4) by (rewrite (Nat.pow_succ_r' 4 (S m));lia).
 split.
 - split;[rewrite Nat.mod_mul by lia;reflexivity|apply Nat.le_0_l].
 - rewrite age_lower. unfold upperTime. rewrite Nat.div_mul by lia.
   change (omitted created) with 0. rewrite Nat.sub_0_r. exact IH.
Qed.
Theorem cycle_dates A b m :
 on_time (S m) (delayed A b m 1) (16*b+cycle_length m).
Proof.
 unfold cycle_length. replace (16*b+4^S (S m)) with ((b+4^m)*4*4)
    by (rewrite !Nat.pow_succ_r';lia).
 split.
 - split;[rewrite Nat.mod_mul by lia;reflexivity|apply Nat.le_0_l].
 - unfold delayed. rewrite age_lower. unfold upperTime. rewrite Nat.div_mul by lia.
   change (omitted (established A 1 b)) with 0. rewrite Nat.sub_0_r.
   change (on_time m (Stamp (established (A/4) 0 b) m 1) ((b+4^m)*4)).
   destruct m as [|m].
   + split;[unfold clockAt;rewrite Nat.mod_mul by lia;reflexivity|].
     split;[reflexivity|]. unfold age.
     change (lost (Stamp (established (A/4) 0 b) 0 1)) with (b+1).
     replace ((b+4^0)*4+4) with ((b+2)*4) by (change (4^0) with 1;lia).
     rewrite Nat.div_mul by lia. lia.
   + split.
     * split;[rewrite Nat.mod_mul by lia;reflexivity|].
       rewrite Nat.div_mul by lia. change (b+0<=b+4^S m). lia.
     * rewrite age_lower. unfold upperTime. rewrite Nat.div_mul by lia.
       change (omitted (established (A/4) 0 b)) with b.
       rewrite Nat.add_comm,Nat.add_sub. exact (created_dates m).
Qed.
Lemma first_date n z Q : on_time n z Q -> clockAt Q=0.
Proof. destruct n;[intros [E _]|intros [[E _] _]];exact E. Qed.

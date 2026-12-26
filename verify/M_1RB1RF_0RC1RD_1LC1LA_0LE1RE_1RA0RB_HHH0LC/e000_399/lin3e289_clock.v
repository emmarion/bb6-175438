From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e259_index.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e283_age lin3e283_request lin3e289_lower.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma divide_budget u n q :
 u*4^S n+q<4^S (S n) -> u*4^n+q/4<4^S n.
Proof.
 rewrite !Nat.pow_succ_r'. replace (u*(4*4^n)) with (4*(u*4^n)) by ring.
 pose proof (Nat.div_mod q 4 ltac:(lia)). lia.
Qed.
Lemma sync_created m s t q :
 clockAt t*4^m+q<4^S m ->
 synced m (Stamp created m s) (t*4^m) q.
Proof.
 revert q. induction m as [|m IH];intros q B.
 - rewrite Nat.mul_1_r. cbn [synced]. rewrite Nat.mul_1_r in B. exact B.
 - replace (t*4^S m) with (t*4^m*4) by (rewrite Nat.pow_succ_r';ring).
   split.
   + split;[rewrite Nat.mod_mul by lia;reflexivity|apply Nat.le_0_l].
   + rewrite age_lower. unfold upperTime. rewrite Nat.div_mul by lia.
     change (omitted created) with 0. rewrite Nat.sub_0_r.
     exact (IH _ (divide_budget _ _ _ B)).
Qed.
Theorem sync_date A b m s t q :
 clockAt t*4^S m+q<4^S (S m) ->
 synced (S m) (delayed A b m s) (16*b+t*4^S m) q.
Proof.
 intro B. replace (16*b+t*4^S m) with ((4*b+t*4^m)*4)
   by (rewrite Nat.pow_succ_r';ring).
 split.
 - split;[rewrite Nat.mod_mul by lia;reflexivity|apply Nat.le_0_l].
 - unfold delayed. rewrite age_lower. unfold upperTime. rewrite Nat.div_mul by lia.
   change (omitted (established A 1 b)) with 0. rewrite Nat.sub_0_r.
   change (synced m (Stamp (established (A/4) 0 b) m s) (4*b+t*4^m) (q/4)).
   pose proof (divide_budget _ _ _ B) as M.
   destruct m as [|m].
   + cbn [synced]. rewrite Nat.mul_1_r. rewrite Nat.mul_1_r in M.
     replace (4*b+t) with (t+b*4) by lia. unfold clockAt in *.
     rewrite Nat.mod_add by lia. exact M.
   + replace (4*b+t*4^S m) with ((b+t*4^m)*4) by (rewrite Nat.pow_succ_r';ring).
     split.
     * split;[rewrite Nat.mod_mul by lia;reflexivity|]. rewrite Nat.div_mul by lia.
       change (b+0<=b+t*4^m). lia.
     * rewrite age_lower. unfold upperTime. rewrite Nat.div_mul by lia.
       change (omitted (established (A/4) 0 b)) with b.
       rewrite Nat.add_comm,Nat.add_sub. exact (sync_created _ s t _ (divide_budget _ _ _ M)).
Qed.
Theorem sync_examples :
 synced 1 (delayed 8 0 0 0) 12 3 /\
 synced 2 (delayed 8 1 1 0) 32 47 /\
 synced 2 (delayed 8 1 1 0) 64 15.
Proof.
 split;[exact (sync_date 8 0 0 0 3 3 ltac:(vm_compute;lia))|].
 split;[exact (sync_date 8 1 1 0 1 47 ltac:(vm_compute;lia))|
        exact (sync_date 8 1 1 0 3 15 ltac:(vm_compute;lia))].
Qed.

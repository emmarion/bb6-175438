From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e259_index lin3e264_layout lin3e283_request lin3e284_shelf lin3e284_period.
Import ListNotations.
From L3 Require Import lin3e289_lower lin3e307_dates lin3e289_clock.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem aligned_cycle A b m s q : q<cycle_length m ->
 lin3e289_lower.synced (S m) (delayed A b m s) (cycle_at b m s) q.
Proof.
 intro H. unfold cycle_at,cycle_length in *.
 replace (s*4^S (S m)) with (s*4*4^S m) by (rewrite (Nat.pow_succ_r' 4 (S m));ring).
 apply sync_date. unfold clockAt. rewrite Nat.mod_mul by lia. exact H.
Qed.
Lemma next_due b m s q : q<cycle_length m ->
 cycle_at b m s + q <= due m b s.
Proof.
 intro B. pose proof (cycle_at_due b m s) as E.
 unfold cycle_at in *. rewrite Nat.mul_succ_l in E. lia.
Qed.
Lemma entry_count b m k : m<=extraCount b (cycle_at b m (S k)).
Proof.
 rewrite cycle_at_due. pose proof (due_capacity m b k). lia.
Qed.

From L3 Require lin3e470_exit_run.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e459_join lin3e465_sweep lin3e470_length lin3e471_path.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem blank_sweep6 :
 exists total, sweep_credit total /\ reaches6 end6 0inf total.
Proof.
 destruct lin3e470_exit_run.blank_terminal6 as (b & z & B & Credit & Run).
 assert (P:4<=terminal6) by (unfold terminal6;lia).
 pose proof (reach_awake 150132233 terminal6 999992308 b z ltac:(lia)
   ltac:(discriminate) ltac:(discriminate) B
   ltac:(unfold terminal6;rewrite N_nat_Z;vm_compute;discriminate) Run) as R.
 rewrite awake_number,train_side in R.
 pose proof (run_section _ _ _ _ (train_test b)
  (Forall_cons (final_class terminal6) I (Forall_nil _)) (train_class _ P)) as Law.
 eexists. split;[|exact (consume _ _ _ _ _ _ Law R)].
 exists b,z. exact (conj B (conj Credit eq_refl)).
Qed.

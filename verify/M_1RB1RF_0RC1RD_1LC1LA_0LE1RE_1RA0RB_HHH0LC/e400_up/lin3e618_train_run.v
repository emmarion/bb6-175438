From BusyCoq Require Individual62 TM.
From L3 Require lin3e465_sweep lin3e470_exit_run lin3e470_length lin3e471_path lin3e472_room lin3e473_tower lin3e473_tower_run lin3e476_entries lin3e502_close lin3e596_reserve lin3e603_seven lin3e608_fold lin3e618_train lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e502_close.
Import ListNotations.
From L3 Require Import lin3e608_fold lin3e596_reserve.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e197_guard.minGap lin3e91_chain.thrD.
Local Open Scope nat_scope.
Local Opaque lin3e573_guard.nextHeight lin3e35_kap.P0K.
From L3 Require Import lin3e471_path lin3e465_sweep lin3e470_length lin3e472_room lin3e473_tower lin3e476_entries lin3e603_seven.
Local Open Scope nat_scope.
Local Opaque lin3e476_step.jump_at.
From L3 Require Import lin3e618_train.
Lemma reserve_real : reserve_fits 3 true finalQ.
Proof.
 destruct lin3e473_tower_run.ready7 as (_ & _ & _ & T & _).
 exact (fit_at 3 true finalQ height7 ltac:(unfold finalQ;lia) (reserve_true _) T (proj1 actual_room)).
Qed.
Theorem train_fold :
 exists total J src, sweep_credit (Z.of_nat total) /\ c0 -[tm]->+ src /\
 foldGate 3 true finalQ total J src.
Proof.
 destruct lin3e470_exit_run.blank_terminal6 as (b & z & B & Credit & Run).
 assert (P:4<=terminal6) by (unfold terminal6;lia).
 pose proof (reach_awake 150132233 terminal6 999992308 b z ltac:(lia)
   ltac:(discriminate) ltac:(discriminate) B
   ltac:(unfold terminal6;rewrite N_nat_Z;vm_compute;discriminate) Run) as R.
 rewrite awake_number,train_side in R.
 pose proof (run_section _ _ _ _ (train_test b)
  (Forall_cons (final_class terminal6) I (Forall_nil _)) (train_class _ P)) as Law.
 destruct R as (s & W & G & n & F & R & Mass & Path).
 destruct (Law _ F) as (dst & Fit & Step).
 assert (Q:64<=finalQ) by (unfold finalQ;lia).
 destruct (last_fold 3 finalQ 999992294%Z 0 dst s W G n _ _ reserve_real R Step
   eq_refl Q ltac:(discriminate) seven_room Fit) as (J & Gate).
 eexists. exists J. eexists. split.
 2:{ exact (conj Path Gate). }
 exists b,z. split;[exact B|]. split;[exact Credit|].
 unfold mass. rewrite Nat2Z.inj_add,Mass. reflexivity.
Qed.

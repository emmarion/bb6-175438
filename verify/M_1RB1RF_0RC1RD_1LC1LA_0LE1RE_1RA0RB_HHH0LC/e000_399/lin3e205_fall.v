From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3w_wipe lin3e17_any lin3b1_jump lin3e35_cst lin3e82_word lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e197_turn lin3e197_bounds lin3e93_sweep lin3e204_marker lin3e38_lvk.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition left3 p := Z.to_nat (2*p4 (S p)).
Definition spent p G := gdead p (Ew (W0 p)-Z.of_nat G).
Theorem fall p G : 10<=p -> (9*p4 (S p)<=Z.of_nat G)%Z ->
 3<=left3 p /\ (0<=spent p G)%Z /\
 forall l r, launch p l G (mk6 *> r) -[tm]->*
 lin3w_wipe.CHr l [2;left3 p] [Tp] (restE p (Ew (W0 p)-Z.of_nat G) r).
Proof.
 intros P A.
 destruct (W0_facts p ltac:(lia)) as (_ & L & B & X & _ & E).
 pose proof (lin3e35_cst.cellsW_le (W0 p)) as C. rewrite L in C.
 pose proof (p4_lin (S p) ltac:(lia)) as M. rewrite <-p4_eq in M.
 pose proof (first_scale p ltac:(lia)) as K. unfold gap1 in K.
 assert (D:(0<=spent p G)%Z) by (unfold spent,gdead;lia).
 split; [unfold left3;lia|]. split;[exact D|].
 assert (J:Rep (KE,[0],p,(Ew (W0 p)-Z.of_nat G)%Z) (W0 p) (N.of_nat G)).
 { split;[exact B|]. split;[exact L|]. split;[reflexivity|]. unfold Eh. cbn [hv];lia. }
 intros l r.
 destruct (death_E 0 p _ _ _ ltac:(lia) J ltac:(lia) ltac:(lia) D l 2 (mk6 *> r)) as (x & T & Y).
 rewrite cl_P in Y by (try discriminate;reflexivity).
 change (hc [0]) with 3 in Y. change (tlen (kT KE)) with 0 in Y.
 replace (left3 p) with x by (unfold left3;lia).
 rewrite Nat2N.id in T. unfold launch. rewrite X. exact T.
Qed.

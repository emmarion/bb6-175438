From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_sim.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Lemma ev_LB a b : a -[tm]->* b -> LB a b 0.
Proof. intro H. apply multistep_evstep_iff in H as (t & R). exists t. split; [cbn; lia|exact R]. Qed.

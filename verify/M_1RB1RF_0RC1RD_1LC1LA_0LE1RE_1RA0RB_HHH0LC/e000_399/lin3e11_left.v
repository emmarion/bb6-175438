From BusyCoq Require TM.
From L3 Require lin3e1b_fastphi2.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_sim.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Lemma LB_ev a b k : LB a b k -> a -[tm]->* b.
Proof. intros (t & _ & R). apply multistep_evstep_iff. exists t. exact R. Qed.
Lemma phiW_O q s : fst (lin3e1b_fastphi2.phiFNW2 (FO q t1) s) = phiO q (N.to_nat s).
Proof.
  rewrite lin3e1b_fastphi2.phiFNW2_eq. pose proof (phiFN_eq (FO q t1) (N.to_nat s)) as E.
  rewrite N2Nat.id in E. rewrite E. reflexivity.
Qed.

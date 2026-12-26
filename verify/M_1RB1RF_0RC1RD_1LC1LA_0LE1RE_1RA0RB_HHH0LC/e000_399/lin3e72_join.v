From L3 Require lin3e73_lke.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e70_step lin3e71_step lin3e72_ind.
Theorem prem_holds : LCIE_prem.
Proof. exact lin3e73_lke.LCIE_all. Qed.
Theorem stepE_closed m0 l : (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> RealL (S m0) (nextE (S m0) l).
Proof. exact (stepE_all prem_holds m0 l). Qed.
Theorem memo_seq_closed n : RealL (S n) (seqL n).
Proof. exact (memo_seq prem_holds n). Qed.

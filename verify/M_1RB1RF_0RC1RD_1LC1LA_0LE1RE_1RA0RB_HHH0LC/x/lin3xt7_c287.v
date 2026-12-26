From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3xt7_reg lin3xt7_fast lin3xs1_l287.
From L3 Require lin3ya2_fastb.
(* lin3xt7_c287: control.  287 (fold, Two / First / Paid; lin3xs1) passes fullRootT, whose root test is only the toll at (C+1)/2. *)
Lemma ctl287 : lin3xt7_reg.fullRootT 282 280 lin3xs1_l287.table=true.
Proof. apply lin3ya2_fastb.xt7_reg_fullRootT_by. vm_cast_no_check (eq_refl true). Qed.

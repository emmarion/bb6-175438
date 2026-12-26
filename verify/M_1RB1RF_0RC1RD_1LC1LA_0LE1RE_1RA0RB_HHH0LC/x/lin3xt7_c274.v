From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3xt7_reg lin3xt7_fast lin3xp7_l274.
From L3 Require lin3ya2_fastb.
(* lin3xt7_c274: control.  274 (pinch, occupied High root at C = 3 mod 4, row two Paid; lin3xp7) passes occAnyT, whose root test reads only the top. *)
Lemma ctl274 : lin3xt7_reg.occAnyT 269 267 lin3xp7_l274.table=true.
Proof. apply lin3ya2_fastb.xt7_reg_occAnyT_by. vm_cast_no_check (eq_refl true). Qed.

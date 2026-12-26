From BusyCoq Require Import Individual62.
From L3 Require Import lin3e56_k4 lin3e67_step.
From Coq Require Import Arith NArith ZArith Bool.
Lemma num4 : NumL lv4.
Proof. split; [apply Nat.leb_le | split; [apply Z.leb_le | split; [apply Z.leb_le|]]]; vm_cast_no_check (eq_refl true). Qed.

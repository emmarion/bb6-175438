From L3 Require perf04_num.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3e23_seq lin3e56_memo lin3e56_k3 lin3e56_k4 lin3e63_step lin3e67_inst lin3e69_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma na3 : lNA lv3 <= WB (lp lv3).
Proof. apply Z.leb_le. vm_cast_no_check (eq_refl true). Qed.
Lemma kOf4 : kOf lv4 = 486%nat.
Proof. rewrite (kOf_val 2 lv4 ltac:(lia) perf04_num.num4 locked4). reflexivity. Qed.

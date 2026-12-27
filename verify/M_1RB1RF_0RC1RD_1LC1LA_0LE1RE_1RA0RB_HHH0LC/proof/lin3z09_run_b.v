From L3 Require Import b2_to_e25_far2 c1_to_e25_sim z04_to_z09_start z09_to_z09_at1330.
From BusyCoq Require Import Individual62.
From L3 Require lin3z04_num4 lin3z09_script4 lin3z09_half.
Import lin3b2_rle lin3s11_tape lin3s14_ltape lin3z04_num4 lin3z09_script4 lin3z09_start lin3zh_engine lin3z09_same lin3z09_at1330 lin3z09_half.
From Coq Require Import List NArith.
Import ListNotations.
(* Moves 1,331 to 2,588 of level 4's run. *)
Lemma part_b : stateb (runN (firstn 1258 (skipn 1330 sc4)) at1330) half = true.
Proof. vm_cast_no_check (eq_refl true). Time Qed.

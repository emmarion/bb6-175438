From L3 Require Import b2_to_e25_far2 c1_to_e25_sim z04_to_z09_start z09_to_z09_at1330.
From BusyCoq Require Import Individual62.
From L3 Require lin3z04_num4 lin3z09_script4.
Import lin3b2_rle lin3s11_tape lin3s14_ltape lin3z04_num4 lin3z09_script4 lin3z09_start lin3zh_engine lin3z09_same lin3z09_parts lin3z09_at1330.
From Coq Require Import List NArith.
Import ListNotations.
(* Moves 1 to 1,330 of level 4's run. *)
Lemma part_a : runTo (firstn 1330 sc4)
  (x4Y d_P d_cnt d_cn d_s d_d d_g d_gd d_L [(S1, 6%N)]
  [TReg 63083 63082; TRun (S0, 30%N); TRun (S1, 6%N); TRun (S0, 6%N); TRun (S1, 3%N); TRun (S0, 1%N); TRun (S1, 6%N)]) at1330 = true.
Proof. vm_cast_no_check (eq_refl true). Time Qed.

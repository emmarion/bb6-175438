From BusyCoq Require BB62.
From L3 Require lin3e53_e3.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b1_jump lin3s11_tape lin3s14_ltape lin3e87_run4 lin3z04_num4 lin3z09_script4 lin3z09_start.
From Coq Require Import List NArith.
Import ListNotations.
From L3 Require Import lin3z09_eng.
Definition x4s : lscfg := x4Y d_P d_cnt d_cn d_s d_d d_g d_gd d_L [(S1, 6%N)]
  [TReg 63083 63082; TRun (S0, 30%N); TRun (S1, 6%N); TRun (S0, 6%N); TRun (S1, 3%N); TRun (S0, 1%N); TRun (S1, 6%N)].
Lemma x4s_eq : x4s = x4d. Proof. exact (x4Y_eq _ _ _ _ _ _ _ _ _ _). Qed.
Definition x4e : lscfg := runY sc4 x4s.
Lemma x4e_view : viewE4 x4e (FVE lin3e53_e3.e3_P) lin3e53_e3.e3_s lin3e53_e3.e3_n lin3e53_e3.e3_Kp lin3e53_e3.e3_np lin3e53_e3.e3_K = true.
Proof. vm_cast_no_check (eq_refl true). Time Qed.

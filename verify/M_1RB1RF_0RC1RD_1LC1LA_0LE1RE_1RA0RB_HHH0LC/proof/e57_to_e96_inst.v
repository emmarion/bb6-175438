(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e106_to_e106_i4 e53_to_e231_rear e56_to_e84_odd e74_to_e96_ind.
From L3 Require lin3e53_q3d lin3e57_d3.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e57_e3.
Import lin3e53_e3 lin3e53_q3d lin3e57_d3.
Local Open Scope N_scope.
Lemma e3_fb57 : e3_mp0 - 2 - h3_cF = q3_Fb.
Proof. apply N.eqb_eq. vm_cast_no_check (eq_refl true). Qed.
End lin3e57_e3.

Module lin3e84_i3.
Import lin3e57_d3 lin3e84_seq lin3perf_ta.
Lemma cF3_eq : cFS 1 = Z.of_N h3_cF.
Proof. destruct (lin3e72_join.memo_seq_closed 1) as (_ & HN & HL & _). rewrite (cFS_even 1 eq_refl), (tAzE_short 2 _ (le_n 2) eq_refl HN HL). apply Z.eqb_eq. vm_cast_no_check (eq_refl true). Qed.
Local Open Scope N_scope.
End lin3e84_i3.

Module lin3e96_inst.
Import lin3e53_e3 lin3e96_ind.
Local Open Scope Z_scope.
Lemma e3_Fb0 : Fb0of 1 (lin3e53_e3.e3_mp0 - 2) = lin3e53_q3d.q3_Fb.
Proof.
  rewrite Fb0of_eq. rewrite lin3e84_i3.cF3_eq.
  replace (Z.to_N (Z.of_N (lin3e53_e3.e3_mp0 - 2) - Z.of_N lin3e57_d3.h3_cF)) with (lin3e53_e3.e3_mp0 - 2 - lin3e57_d3.h3_cF)%N by lia.
  exact lin3e57_e3.e3_fb57.
Qed.
End lin3e96_inst.

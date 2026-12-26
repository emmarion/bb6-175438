From L3 Require lin3e52_even lin3e84_d4 lin3e84_i3 lin3e84_i4 perf04_lp.
From L3 Require Import lin3b1_jump lin3e35_kap lin3e53_e3.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e22_chk lin3e23_end.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e84_seq lin3e91_chain.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma e3_fn : lin3e52_even.freeE lin3e53_e3.e3_st lin3e53_e3.e3_Kp 3924 lin3e53_e3.e3_sp lin3e53_e3.e3_np (pinchK 1)
              = Some (lin3e53_e3.e3_P, lin3e53_e3.e3_nf, lin3e53_e3.e3_mp0, lin3e53_e3.e3_g).
Proof. rewrite lin3e84_i3.K3_eq. exact lin3e53_e3.e3_chk. Qed.
Lemma e4_thrD_b : (Z.of_N lin3e84_d4.r4_cF + (10 * Z.of_N (LpN (P0K (S 3 + 2))) + EvEK 15698 (lin3e23_end.x0N (S 3 + 2)) + 6 * Z.of_nat 15698 + 20) <=? 2 ^ 62810) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma e4_thrD : thrD 2 <= 2 ^ 62810.
Proof.
  unfold thrD. rewrite roomNeed_eq, perf04_lp.lp4_eq, lin3e84_i4.cF4_eq. apply Z.leb_le. exact e4_thrD_b.
Qed.

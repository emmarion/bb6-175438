From L3 Require lin3c7_cross.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e29_chain lin3e21_res lin3e56_k5 lin3e64_end lin3e77_real.
From L3 Require Import lin3e63_step lin3e72_ind lin3e72_join lin3e74_rec lin3e71_step lin3e95_end lin3e35_kap lin3e36_res lin3perf_so.
From L3 Require lin3z06_k5 lin3e81_inst.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma specO_setM m l a b fb : specO m (setM l a b) fb = specO m l fb.
Proof. unfold specO. rewrite lin3e81_inst.setM_kOf. reflexivity. Qed.
Lemma real5 : RealL 3 (setM lv5 0 0).
Proof. rewrite <- seq2_eq. exact (memo_seq_closed 2). Qed.
Lemma spec5 : specO 3 lv5 0%N = Some (e4b_st, 4%N).
Proof.
  rewrite <- (specO_setM 3 lv5 0 0 0%N). rewrite (specO_short 3 _ 0%N (le_S _ _ (le_S _ _ (le_n 1))) eq_refl real5).
  vm_cast_no_check (eq_refl (Some (e4b_st, 4%N))).
Qed.
Lemma G5 : gapEnd (3 + 2) 1953 4 = e4b_G.
Proof.
  pose proof (gap_odd 3 _ (le_S _ _ (le_S _ _ (le_n 1))) eq_refl real5) as E.
  rewrite lin3e81_inst.setM_kOf, lin3z06_k5.k5v in E.
  change (1958 - i0K (3 + 2) - 1)%nat with 1953%nat in E. rewrite E. vm_cast_no_check (eq_refl e4b_G).
Qed.

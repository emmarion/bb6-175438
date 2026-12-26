From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e53_e3 lin3e57_fun lin3e57_d3 lin3e74_rec lin3e84_seq lin3perf_ta.
From L3 Require lin3e72_join.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Lemma K3_eq : pinchK 1 = e3_K.
Proof. rewrite (pinchK_even 1 eq_refl), seq1_eq. apply lN_eqb_true. vm_cast_no_check (eq_refl true). Qed.
Lemma cF3_eq : cFS 1 = Z.of_N h3_cF.
Proof. destruct (lin3e72_join.memo_seq_closed 1) as (_ & HN & HL & _). rewrite (cFS_even 1 eq_refl), (tAzE_short 2 _ (le_n 2) eq_refl HN HL), seq1_eq. apply Z.eqb_eq. vm_cast_no_check (eq_refl true). Qed.
Local Open Scope N_scope.

From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e74_rec lin3e84_seq lin3e84_d4 lin3perf_ta.
From L3 Require lin3e72_join.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Lemma cF4_eq : cFS 2 = Z.of_N r4_cF.
Proof. destruct (lin3e72_join.memo_seq_closed 2) as (_ & HN & HL & _). rewrite (cFS_odd 2 eq_refl), (tAz_short 3 _ (le_S _ _ (le_S _ _ (le_n 1))) HN HL), seq2_eq. apply Z.eqb_eq. vm_cast_no_check (eq_refl true). Qed.
Local Open Scope N_scope.

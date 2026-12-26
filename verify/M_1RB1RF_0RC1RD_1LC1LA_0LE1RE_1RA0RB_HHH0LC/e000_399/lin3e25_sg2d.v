From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e25_sim lin3e25_ck2 lin3perf_simk.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma seg10 : simB (2 ^ 33) 100 ck9 ck10 = true.
Proof. rewrite <- simBK_eq. vm_cast_no_check (eq_refl true). Qed.
Lemma seg11 : simB (2 ^ 33) 100 ck10 ck11 = true.
Proof. rewrite <- simBK_eq. vm_cast_no_check (eq_refl true). Qed.
Lemma seg12 : simB (2 ^ 33) 100 ck11 ck12 = true.
Proof. rewrite <- simBK_eq. vm_cast_no_check (eq_refl true). Qed.

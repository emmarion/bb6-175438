From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e25_sim lin3e25_ck2 lin3perf_simk.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma seg13 : simB (2 ^ 33) 100 ck12 ck13 = true.
Proof. rewrite <- simBK_eq. vm_cast_no_check (eq_refl true). Qed.
Lemma seg14 : simB (2 ^ 33) 100 ck13 ck14 = true.
Proof. rewrite <- simBK_eq. vm_cast_no_check (eq_refl true). Qed.
Lemma seg15 : simB (2 ^ 33) 100 ck14 ck15 = true.
Proof. rewrite <- simBK_eq. vm_cast_no_check (eq_refl true). Qed.

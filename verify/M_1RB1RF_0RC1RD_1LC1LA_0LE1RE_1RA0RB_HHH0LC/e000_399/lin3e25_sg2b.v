From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e25_sim lin3e25_ck2 lin3perf_simk.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma seg4 : simB (2 ^ 33) 100 ck3 ck4 = true.
Proof. rewrite <- simBK_eq. vm_cast_no_check (eq_refl true). Qed.
Lemma seg5 : simB (2 ^ 33) 100 ck4 ck5 = true.
Proof. rewrite <- simBK_eq. vm_cast_no_check (eq_refl true). Qed.
Lemma seg6 : simB (2 ^ 33) 100 ck5 ck6 = true.
Proof. rewrite <- simBK_eq. vm_cast_no_check (eq_refl true). Qed.

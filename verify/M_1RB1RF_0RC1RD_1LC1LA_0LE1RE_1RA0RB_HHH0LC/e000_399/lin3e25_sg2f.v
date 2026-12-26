From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e25_sim lin3e25_ck2 lin3perf_simk.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma seg16 : simB (2 ^ 33) 100 ck15 ck16 = true.
Proof. rewrite <- simBK_eq. vm_cast_no_check (eq_refl true). Qed.
Lemma seg17 : simB (2 ^ 33) 100 ck16 ck17 = true.
Proof. rewrite <- simBK_eq. vm_cast_no_check (eq_refl true). Qed.
Lemma seg18 : simB (2 ^ 33) 100 ck17 ck18 = true.
Proof. rewrite <- simBK_eq. vm_cast_no_check (eq_refl true). Qed.

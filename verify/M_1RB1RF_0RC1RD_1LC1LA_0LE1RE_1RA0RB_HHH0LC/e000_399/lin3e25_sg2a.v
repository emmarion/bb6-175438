From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e25_sim lin3e25_ck2 lin3perf_simk.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma seg1 : simB (2 ^ 33) 2000 rc0 ck1 = true.
Proof. rewrite <- simBK_eq. vm_cast_no_check (eq_refl true). Qed.
Lemma seg2 : simB (2 ^ 33) 100 ck1 ck2 = true.
Proof. rewrite <- simBK_eq. vm_cast_no_check (eq_refl true). Qed.
Lemma seg3 : simB (2 ^ 33) 100 ck2 ck3 = true.
Proof. rewrite <- simBK_eq. vm_cast_no_check (eq_refl true). Qed.

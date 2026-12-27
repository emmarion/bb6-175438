From L3 Require Import e22_to_e122_dig e25_to_e74_c0 e29_to_e67_alg e56_to_e57_ev.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import lin3e65_lock.
From Coq Require Import List Arith NArith ZArith Bool.
Import lin3e56_memo lin3e23_val3 lin3e25_val3 lin3e56_k4 lin3e22_val3.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma K4 : KfL 978 = K_e3. Proof. vm_compute. reflexivity. Qed.
Lemma f4 : lp lv4 = 978%nat /\ lc lv4 = c_e3 /\ lgA lv4 = gA_e3 /\ lgB lv4 = gB_e3 /\ map N.to_nat (lTkA lv4) = KAc_e3. Proof. repeat split. Qed.

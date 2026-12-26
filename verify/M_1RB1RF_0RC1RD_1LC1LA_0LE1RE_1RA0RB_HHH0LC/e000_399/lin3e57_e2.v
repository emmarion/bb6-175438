From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e23_val3 lin3e52_e2 lin3e57_d2.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma e2_gap57 : h2_cF + 2 <= e2_m0.
Proof. apply N.leb_le. vm_cast_no_check (eq_refl true). Qed.
Lemma e2_fb57 : e2_m0 - 2 - h2_cF = Fb00_e3.
Proof. apply N.eqb_eq. vm_cast_no_check (eq_refl true). Qed.

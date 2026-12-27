From L3 Require Import e23_to_e56_k5 e52_to_e53_q3.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e57_d3.
Import lin3e53_e3 lin3e53_q3d lin3e57_d3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma e3_gap57 : h3_cF + 2 <= e3_mp0.
Proof. apply N.leb_le. vm_cast_no_check (eq_refl true). Qed.
Lemma e3_fb57 : e3_mp0 - 2 - h3_cF = q3_Fb.
Proof. apply N.eqb_eq. vm_cast_no_check (eq_refl true). Qed.

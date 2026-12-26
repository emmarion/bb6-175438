From BusyCoq Require BB62.
From L3 Require lin3e25_body lin3e366_join lin3e371_drain lin3e472_m4 lin3e472_m4_run lin3e472_return lin3e472_room lin3e473_guards lin3e473_tower lin3e473_window lin3e59_chain lin3e91_chain.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e25_body lin3e371_drain lin3e366_join lin3e91_chain lin3e472_m4 lin3e472_room lin3e472_return lin3e473_guards lin3e473_window.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 depthD throughD lin3e35_kap.PK lin3e35_kap.P0K.
From L3 Require Import lin3e473_tower.
Lemma ready7 : ready_regular 3 (Fb1R 4) height7 1 9 11 seven_tail.
Proof.
 split.
 - exact (conj (le_n 5) (conj eq_refl (conj seven_fits (conj (le_n 9)
    (conj seven_gates (conj seven_permit (conj seven_exceeds (conj window7
      (conj seven_tokens seven_enable))))))))).
 - split;[exact (proj1 early_seven)|]. split;[exact (proj2 early_seven)|].
   split;[change (throughD 7 (depthD 7)+3<=height7);unfold height7,finalQ;pose proof train7;lia|].
   split;[|exact lin3e472_m4_run.M4].
   unfold seven_tail,frozen_tail. apply lin3e59_chain.Fin_fzB.
   apply (Fin_app [S1]). exact (Fin_den []).
Qed.

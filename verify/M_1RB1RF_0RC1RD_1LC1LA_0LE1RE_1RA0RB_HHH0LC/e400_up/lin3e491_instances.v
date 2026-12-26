From BusyCoq Require BB62.
From L3 Require lin3e25_body lin3e472_return lin3e476_step lin3e59_chain lin3e91_sweep lin3e96_ind.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e96_ind.
Import ListNotations.
From L3 Require Import lin3e476_step lin3e25_body lin3e472_return lin3e59_chain lin3e91_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma right_finite bare q : Fin (right_at bare q).
Proof.
 destruct bare;unfold right_at.
 - unfold frozen_tail. apply lin3e59_chain.Fin_fzB. apply (Fin_app [S1]). exact (Fin_den []).
 - cbn [farS]. apply Fin_app. apply Fin_pow. exact (lin3e91_sweep.Fin_XO _).
Qed.
Local Opaque lin3e373_return.jumpSize lin3e366_join.depthD lin3e371_drain.throughD lin3e93_sweep.p4 lin3e35_kap.PK lin3e35_kap.P0K.

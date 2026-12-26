From L3 Require lin3d25_train lin3e25_body lin3e50_btrain lin3e51_wake lin3e91_sweep lin3e96_ind lin3i14_e476_step.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d25_train lin3e96_ind.
Import ListNotations.
From L3 Require Import lin3e51_wake lin3e50_btrain lin3i14_e476_step lin3e25_body lin3e91_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma right_finite bare q : Fin (right_at bare q).
Proof.
 destruct bare;unfold right_at.
 - generalize (lin3e51_wake.dts (S q)). intro l. induction l as [|h l IH];cbn [lin3d25_train.trainR].
   + apply (Fin_app lin3e50_btrain.Db). exact (Fin_den []).
   + apply Fin_app. apply Fin_pow. exact IH.
 - cbn [farS]. apply Fin_app. apply Fin_pow. exact (lin3e91_sweep.Fin_XO _).
Qed.
Local Opaque lin3e35_kap.PK lin3e35_kap.P0K.

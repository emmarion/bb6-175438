From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val lin3e51_wake.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3d25_train.
Import ListNotations.
From L3 Require Import lin3e213_train lin3d31_death lin3d0_closure lin3e107_cons lin3e107_cfold lin3d14_kappa lin3e82_word lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma absorb_cost q p W m X k :
 length W=S q ->
 (forall l r,
 cfgR l m (enc (2::dg W)) ([S0]^^(6*Lp p) *> trainR (dts p) (DdE *> r)) -[tm]->*
 cfgR l k (lin3e82_word.regP [0] X) (tc t1 *> r)) ->
 k + cl K1 [0] X <= m + 9*S q + 19 + 6*Lp p + trainMass p.
Proof.
 intros L H.
 pose proof (conserve_R m (enc (2::dg W)) ([S0]^^(6*Lp p)++trainL (dts p)++DdE)
   k (lin3e82_word.regP [0] X) (tc t1)) as A.
 specialize (A ltac:(intros l r;rewrite !Str_app_assoc,<-trainR_L;exact (H l r))).
 rewrite !length_app,lpow_length,<-dts_dtsN,trainL_len,rl_enc in A.
 change (length DdE) with 14 in A.
 cbn [length dsum] in A. rewrite dg_len',L in A.
 pose proof (dsum_dg_le W) as D. rewrite L in D.
 change (k+(rl (lin3e82_word.regP [0] X)+length (tc t1))<=m+9*S q+19+6*Lp p+tlenN (dtsN p)).
 lia.
Qed.

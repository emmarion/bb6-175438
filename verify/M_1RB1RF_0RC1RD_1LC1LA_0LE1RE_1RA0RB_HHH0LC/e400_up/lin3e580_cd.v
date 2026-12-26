From L3 Require lin3c9_glue lin3d23_casc lin3s_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3k_phi lin3s7_blk.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e31_child lin3d31_child lin3e19_head.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma cd_sweep v : NF v ->
 lin3s_frame.psweep [3] (enc (dg (v++[pC;pDp]) ++ [0])) =
 Some (2::2::3::3::2::stk (dg v)++[3]).
Proof.
 intro H. rewrite dg_app. cbn [dg pdig app]. rewrite <-app_assoc.
 rewrite enc_app,(psweep_01app _ _ _ (dg_le1 v H)). reflexivity.
Qed.
Lemma cd_walk v : NF v ->
 lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE 1) 2 ++ 3::3::2::stk (dg v)++[3]) [Tp] =
 enc (2::dg (v++[pD;pA])++[0;1]).
Proof.
 intro H. cbn [keyE lin3c9_glue.c7toks app].
 assert (E:3::2::2::3::3::2::stk (dg v)++[3]=stk (1::dg v++[0;1;1;0;0;1])).
 { unfold stk. cbn [map rev]. rewrite map_app,rev_app_distr. reflexivity. }
 rewrite E. pose proof (walk_stk (1::dg v++[0;1;1;0;0;1]) [Tp] ltac:(discriminate) eq_refl) as W.
 rewrite (walk_wfold _ _ _ W). cbn [inc_head tl0]. rewrite app_nil_r.
 rewrite dg_app,<-app_assoc. reflexivity.
Qed.

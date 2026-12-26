From BusyCoq Require BB62 Helper.
From L3 Require lin3m2_ahalf lin3w_wipe.
From Coq Require Import Bool.
From L3 Require Import lin3e9_inv.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3e234_fall.
Import ListNotations.
Local Open Scope nat_scope.
Lemma over_frozen l Bs f a t r : (2<=a)%N ->
 overflow3 l Bs f a t r=
 lin3w_wipe.CHr (ls l (btoks Bs)) [] (repeat Tp (S (N.to_nat a-2))) (lin3m2_ahalf.WOv f *> [S0]^^t *> r).
Proof.
 intro A. unfold overflow3,lin3w_wipe.CHr.
 rewrite <-(app_nil_r (repeat Tp (S (N.to_nat a-2)))),rs_repP.
 set (v:=N.to_nat a-2). replace (N.to_nat a) with (S (S v)) by (unfold v;lia). reflexivity.
Qed.

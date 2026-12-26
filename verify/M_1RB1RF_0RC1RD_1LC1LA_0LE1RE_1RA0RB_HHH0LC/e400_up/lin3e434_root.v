From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e309_rate lin3e309_normalize lin3e134_tok lin3e38_l1c lin3e224_balance lin3e224_guard lin3e308_gate.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e27_geo lin3e38_sz lin3e38_k2 lin3e309_factors lin3e224_class lin3e92_inv lin3e83_law.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem root_ratio_at ka i t : (3<=ka)%nat ->
 largeExp ka i t ->
 2^105*(lin3e308_gate.amount ka i t)*root_power ka<=(vL lam2 (kap2K ka) (balanceAt ka i t))*base_power ka<=
 2^109*(lin3e308_gate.amount ka i t)*root_power ka.
Proof.
 intros K E.
 assert (F:expOK i (2+t)) by (unfold expOK,largeExp in *;lia).
 unfold balanceAt,root_power,lin3e308_gate.amount.
 rewrite factor_balance,(vv_tok ka K i (2+t) ltac:(lia) F),raised_power.
 replace (magnify ka*(17*Yq ka i (2+t)*(5*Bq ka-1)))
  with (magnify ka*(17*(5*Bq ka-1))*Yq ka i (2+t)) by ring.
 apply normalized.
 - exact (proj1 (lin3e134_tok.A_big ka K)).
 - apply base_four.
 - apply lin3e92_inv.Yq_pos;auto;lia.
 - unfold magnify. apply magnification.
   + exact (lin3e38_sz.A_big _ (lin3e38_sz.regP ka K)).
   + unfold upperSlope. rewrite (FF_A ka K). reflexivity.
 - exact (cubic_factor _ K).
Qed.

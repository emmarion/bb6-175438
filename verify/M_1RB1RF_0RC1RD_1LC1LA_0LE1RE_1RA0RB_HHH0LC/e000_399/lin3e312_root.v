From L3 Require lin3e255_tick lin3e257_measured lin3e259_block lin3e263_age lin3e290_peak lin3e303_exact lin3e309_factors lin3e309_five lin3e311_bounds lin3e312_test lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e255_tick lin3e263_age lin3e259_block lin3e257_measured.
Import ListNotations.
From L3 Require Import lin3e290_peak lin3e303_exact lin3e309_five lin3e309_factors lin3e312_test lin3e311_bounds.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition block_prices ka A b m Q q :=
 prices_fit ka 0 (S m) (established A 1 b) Q (root_value ka A Q) q.
Local Opaque currentR lin3e27_geo.vL lin3e39_inst.lamT lin3e304_many.threshold lin3e39_inst.kapT.
Lemma root_local ka v A b Q q : 3<=ka ->
 (local_price ka 0 (established A 1 b) Q (root_value ka A Q) q <->
  fits_at (lowD ka v) (established A 1 b) Q (currentR ka A Q) q).
Proof.
 intro K. symmetry.
 assert (D:LvD (lowD ka v)) by (apply root_ok;exact K).
 assert (M:numeric_row ka 0 (lowD ka v)) by (repeat split;reflexivity).
 exact (local_equiv ka 0 (established A 1 b) Q q (lowD ka v) (currentR ka A Q) D M).
Qed.
Lemma five_first q :
 local_price 5 0 (established 8 1 1) 144 weight0 q <-> q<=52.
Proof.
 unfold weight0. rewrite (root_local 5 3 8 1 144 q ltac:(lia)),five_root_prefix. lia.
Qed.
Lemma weight_one : pass_weight 5 0 (established 8 1 1) 144 weight0=weight1.
Proof. unfold pass_weight. change (countAt (established 8 1 1) 144) with 78. reflexivity. Qed.
Lemma weight_two : pass_weight 5 1 (established 2 0 1) 36 weight1=weight2.
Proof. unfold pass_weight. change (countAt (established 2 0 1) 36) with 18. reflexivity. Qed.

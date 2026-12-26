From L3 Require lin3e221_loop lin3e223_place lin3e257_measured lin3e259_block lin3e259_index lin3e263_age lin3e27_geo lin3e283_age lin3e283_live lin3e302_pure lin3e309_factors lin3e313_five lin3e313_peel lin3e320_input lin3e39_inst lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e27_geo lin3e39_inst.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e221_loop lin3e259_block lin3e283_live lin3e263_age lin3e259_index lin3e257_measured lin3e283_age lin3e313_peel lin3e313_five lin3e302_pure lin3e309_factors.
From Coq Require Import String.
From L3 Require Import lin3e320_input.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition mid_value := vL (lamT 1) (kapT 5 1) middle_cash.
Local Opaque factor vL lamNext currentR next_cash DatedInv lin3e137_cnt.cntA.
Lemma root_product n N l Rt v x u y tail A z Q top c :
 let ka:=level n in let d:=lowD ka v in let f:=d3K ka x u y in
 let t:=countAt (source z) Q in
 TowD (d::f::tail) -> DatedInv n N l Rt (d::f::tail) A z Q top c -> clockAt Q=O ->
 (lamNext lam2*lam2^Z.of_nat t)*vL (lamT 1) (kapT ka 1) (next_cash d z Q (currentR ka A Q))=
 factor (upperP ka) lam2*muL lam2^Z.of_nat (t-1)*root_value ka A Q.
Proof.
 intros ka d f t D T C. exact (dated_product n N l Rt v f tail A z Q top c D T C).
Qed.
Local Opaque lam2 muL lamT kapT upperP root_value.

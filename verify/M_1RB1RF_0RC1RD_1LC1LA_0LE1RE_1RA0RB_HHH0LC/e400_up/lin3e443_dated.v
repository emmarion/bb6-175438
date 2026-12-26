From L3 Require lin3e20_zone lin3e258_forecast lin3e263_rule lin3e263_tick lin3e273_local lin3e281_clear lin3e283_scheme lin3e299_pay lin3e300_plan lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e299_pay lin3e273_local lin3e283_scheme lin3e258_forecast lin3e263_tick lin3e263_rule lin3e300_plan lin3e281_clear.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque payable forecast reset_top.
Lemma single_reset d s z Q r P u top :
 scheduled [d] [s] z Q top -> fullAt Q=true -> P=Pnx (dP d) ->
 payable d r top -> forecast d r top=u ->
 full_payment [d] [s] r P u /\
 scheduled [d] (reset_rows [d] [s] r) z (Q+1) (reset_top d r top).
Proof.
 intros [A [_ E]] B Size Pay Out. subst top.
 destruct (full_form _ _ _ A B) as (rs & H & g & gf & ->).
 split;[exact (conj Pay (conj Size (eq_sym Out)))|].
 split;[exact (dated_reset _ _ _ _ _ _ _ _ A)|].
 split;[reflexivity|exact (empty_fields _ _ _ _)].
Qed.
Local Opaque scheduled rows_at full_payment TInv reset_rows lin3e227_relay.balanceAt.

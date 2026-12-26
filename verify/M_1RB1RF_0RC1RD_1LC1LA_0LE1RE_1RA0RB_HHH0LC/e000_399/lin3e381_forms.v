From BusyCoq Require BB62 Helper.
From L3 Require lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_asc lin3e9_ret lin3e25_body lin3r_round lin3c9_glue lin3e9_inv.
Import ListNotations.
From L3 Require Import lin3e381_exit.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition formRows (frozen:bool) l y r :=
 if frozen then l {{C}}> [S1] *> [S0]^^y *> r
 else lin3w_wipe.CHr l [2;y] [Tp] r.
Definition tailRows (frozen:bool) r := if frozen then r else mk6 *> r.
Lemma both_forms frozen y l Bs Us r : 2<=y -> Fin r ->
 exists Rt R0 extra v, tailRows frozen r=den Rt 0inf /\
 ge2 extra /\ (2<=v)%N /\
 gapsR extra ([S0]^^(N.to_nat (v-2)) *> den R0 0inf)=
   [S0]^^(N.to_nat (N.of_nat y-2)) *> den Rt 0inf /\
 formRows frozen (ls (ls l (btoks Bs)) (btoks Us)) y r=Walk l (extra++Us++Bs) v R0.
Proof.
 intros Y F. destruct frozen.
 - destruct F as (R & E).
   exists R,R,(@nil N),(N.of_nat y). split;[exact E|]. split;[constructor|].
   split;[lia|]. split;[reflexivity|].
   unfold formRows,Walk. rewrite <-E,Nat2N.id. cbn [app]. rewrite btoks_app,lin3c9_glue.ls_app.
   reflexivity.
 - destruct (exit_rows y l Bs Us r F) as (Rt & R0 & Rear & Gap & Eq).
   exists Rt,R0,[N.of_nat y],2%N. split;[exact Rear|].
   split;[constructor;[lia|constructor]|]. exact (conj (N.le_refl _) (conj Gap Eq)).
Qed.

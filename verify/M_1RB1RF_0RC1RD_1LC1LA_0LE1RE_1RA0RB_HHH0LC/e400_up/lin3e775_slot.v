From BusyCoq Require BB62.
From L3 Require lin3e17_ret lin3e20_zone lin3e775_law lin3e775_walk lin3m2_ahalf.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3m2_ahalf lin3e17_ret lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR lin3e570_row.rowIn.
From L3 Require Import lin3e775_law lin3e775_walk.
Local Open Scope Z_scope.
Definition shortBack P x g R :=
 let '(n,T,v):=priceSeek P x in let q:=(P+(P-n))%nat in
 trailRuns [Z.to_N (v-2); Z.to_N (shortToken q n T-2)]
  (sRuns (WOv (2*P+3))++(S0,Z.to_N (Z.of_N g-4-shortCost q n T))::R).
Local Open Scope Z_scope.
Local Opaque lin3e9_inv.mZ lin3e40_w4.c4h lin3e38_lvl.PL overPrice lin3e767_cross.contactData lin3e525_tick.sixGap priceSeek lin3e775_clock.stopped.

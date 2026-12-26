From L3 Require lin3e267_class lin3e39_inst lin3e437_six lin3e550_first lin3e554_source lin3e565_tail lin3e566_law lin3e568_cut lin3e572_depth lin3e572_real lin3e572_step lin3e573_guard lin3e573_third lin3e574_hit lin3e576_lower lin3e577_depth lin3e577_third.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e550_first.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
From L3 Require Import lin3e437_six.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e554_source.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e565_tail lin3e566_law lin3e568_cut lin3e572_step lin3e572_depth lin3e572_real lin3e577_depth lin3e267_class lin3e573_guard lin3e573_third lin3e574_hit lin3e576_lower lin3e577_third.
Local Open Scope nat_scope.
Definition fourthData k y := rowDataOf (d5K k 0 0 0)
  (nextBase (highD k) (thirdValue k 0)) (thirdLength y) (nextHeight k).
Lemma third_link k x y i :
 60<=k -> firstPrice k x -> firstThird k x y -> nextHeight k+3<=i ->
 wideLink i (thirdData k x) (fourthData k y).
Proof.
 intros K X Y Cap.
 destruct (ch45_K k 0 0 0 0 0 0 ltac:(lia)) as (P & B & C & _).
 split.
 - split;[exact P|]. split;[exact B|]. rewrite kapLv_unf. exact C.
 - split.
   + change (nextBase (highD k) (thirdValue k 0)=nextBase (highD k)
       (nextBase (secondD k) (initialUpper k))).
     rewrite (actual_third k x K X). reflexivity.
   + split;[reflexivity|]. pose proof (proj1 (third_interval k x y K X Y)).
     exact (proj2 (third_wide_guard k x y i (thirdLength y) K X Y)
       (conj Cap (proj1 (third_tail y ltac:(lia))))).
Qed.
Definition prependRows k x (rows:nat->rowData) l :=
 match l with 0=>secondData k x | 1=>thirdData k x | S (S j)=>rows j end.

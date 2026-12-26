From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e41_tow lin3e42_fast lin3e537_cross lin3e570_ready lin3e570_row lin3e583_block lin3e583_four lin3i25_sizes lin3i27_grow lin3x17_row lin3x34_c_h50_bridge.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e537_cross lin3e20_zone lin3e223_place lin3e42_fast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3e583_four lin3e583_block lin3e570_row lin3e570_ready lin3i25_sizes.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation loneAdmission := lin3e537_cross.loneAdmission.
Local Notation initialBill := lin3e583_four.initialBill.
Local Notation rowRect := lin3x17_row.rowRect.
Local Opaque lin3h22_values.amountAt.
From L3 Require Import lin3i27_grow.
Section Tower.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation C := (Pnx (upperP (level n))).
Local Notation baseT := (lin3i27_grow.baseT n d2 dsc).
Local Notation baseT_low := (lin3i27_grow.baseT_low n d2 dsc).
Local Notation lowD := (lin3i27_grow.lowD d2 dsc).
Local Notation lowR := (lin3i27_grow.lowR n d2 dsc).
Definition towerOK (m:nat) : Prop :=
 (forall i c, i+c=m -> dP (dsc i)=rowP C (S i) /\ RegA (dP (dsc i)) /\
    (forall j, j<=3*4^c-3 -> routePaid (dsc i) (baseT i) j) /\
    (forall u, u<=3*4^(S c)-3 -> rowIn (dsc i) (baseT i) u=childClock (lowD i) (lowR i) u)) /\
 loneAdmission (dsc m) (baseT m) /\ initialBill (dsc m) (baseT m).
Theorem tower_rects (m:nat) (Wt:nat->Z) (Ut Kt:nat->nat) :
 (forall i c, i+c=m -> dP (dsc i)=rowP C (S i) /\
    rowRect (dsc i) (Wt i) (childClock (lowD i) (lowR i)) (Ut i) (Kt i) /\
    12*4^c<=Ut i /\ 6*4^c<=Kt i) ->
 towerOK m.
Proof.
 intro H. split.
 - intros i c E. destruct (H i c E) as (EP & R & HU & HK). pose proof (pow4_pos c) as Pc.
   rewrite (baseT_low i). split;[exact EP|]. split;[exact (proj1 (proj2 R))|]. split.
   + intros j Hj. exact (lin3x34_c_h50_bridge.rect_paid _ _ _ _ _ R j ltac:(lia) ltac:(lia)).
   + intros u Hu. symmetry. apply (lin3x34_c_h50_bridge.rect_input _ _ _ _ _ R u).
     rewrite (Nat.pow_succ_r' 4 c) in Hu. lia.
 - destruct (H m 0 ltac:(lia)) as (_ & R & HU & HK). change (4^0) with 1 in HU,HK. rewrite (baseT_low m). split.
   + exact (lin3x34_c_h50_bridge.rect_lone _ _ _ _ _ R).
   + exact (lin3x34_c_h50_bridge.rect_bill _ _ _ _ _ R ltac:(lia) ltac:(lia)).
Qed.
End Tower.

(* lin3xs6_z_v11_enter: lin3v11_enter WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v11_enter. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e221_loop lin3e358_entry lin3e35_kap lin3e56_memo lin3e584_plan lin3e626_kind lin3e690_price lin3e72_ind lin3e740_train lin3xs6_z_e740_train lin3e756_wide lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3i02_room lin3i14_e756_wide lin3i14_entry lin3i44_wake lin3xs6_z_i44_wake lin3r_rules lin3v11_ice lin3xs6_z_v11_ice.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e56_memo lin3e72_ind lin3f10_guard lin3xs6_z_f10_guard lin3e221_loop lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3v11_enter.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Theorem ice_enterG r m P q p b R (c:Q*tape) j e z :
 let u:=q+p+2 in
 lin3xs6_z_f10_guard.rOK r ->
 3<=m -> 9<=level m -> c0 -[tm]->+ c ->
 lin3e740_train.trainRoom P q p -> 66<=q -> lin3e626_kind.suffix lin3e626_kind.FrozenV p=den R 0inf ->
 lin3xs6_z_i44_wake.measuredRearR r e m P q b R c ->
 (4*Z.of_nat (lin3e56_memo.lp (lin3e72_ind.seqL m))+12<=j)%Z -> (2*Z.of_nat (lin3e56_memo.lp (lin3e72_ind.seqL (S m)))<=j)%Z ->
 (2*Z.of_nat (P0K (S (S m)+2))+2<=j)%Z -> (j+10<=Z.of_nat P)%Z ->
 P+8<=e -> q+p+3+5<=e -> S (P0K (level m))<=q+p+3 ->
 lin3e584_plan.altitude (level m) (level m-8)+80<=u-17 ->
 0<z -> z+7<=level m -> lin3e690_price.affordable (level m) z true u ->
 e<=lin3e584_plan.altitude (level m) (S z) ->
 exists gd (src:Q*tape), c -[tm]->+ src /\ lin3i14_entry.iceAfter m u gd src /\
  lin3i14_e756_wide.Wide m true u gd (gd mod 4) z lin3e756_wide.Inner src.
Proof.
 intros u Rr M K Start Room Q66 Tail At J1 J2 J3 J4 E1 E2 E3 Al Z0 Z7 Af Le.
 destruct (lin3xs6_z_v11_ice.ice_sweep_capG r m P q p b R c j e Rr Room Q66 Tail At J1 J2 J3 J4 E1 E2 E3)
   as (a & gd & Big & Thr & Cap & Eg & Run).
 pose proof (lin3i02_room.room_gap m a gd _ Big Thr Eg) as Rm.
 replace (q+p+3) with (S u) in Run by (unfold u;clear;lia).
 assert (Rm2:lin3e358_entry.room_after m gd (3*p4 (u-17))%Z).
 { refine (lin3i14_entry.room_less m gd _ _ _ Rm).
   assert (X:(p4 (u-17)<=p4 (q+p+3-17))%Z).
   { rewrite !lin3e93_sweep.p4_eq. apply Z.pow_le_mono_r;[clear;lia|]. unfold u. clear. lia. }
   clear - X. lia. }
 pose proof (lin3i14_entry.ice_after m u gd _ M K (progress_trans _ _ _ _ Start Run) eq_refl Rm2 Al) as After.
 assert (G:(Z.of_nat gd<=p4 (lin3e584_plan.altitude (level m) (S z)-3))%Z).
 { assert (X:(p4 (e-3)<=p4 (lin3e584_plan.altitude (level m) (S z)-3))%Z).
   { rewrite !lin3e93_sweep.p4_eq. apply Z.pow_le_mono_r;[clear;lia|]. clear - Le. lia. }
   clear - X Cap. lia. }
 exists gd. eexists. split;[exact Run|]. split;[exact After|].
 exact (lin3i14_entry.ice_wide m u gd z _ After Z0 Z7 Af G).
Qed.

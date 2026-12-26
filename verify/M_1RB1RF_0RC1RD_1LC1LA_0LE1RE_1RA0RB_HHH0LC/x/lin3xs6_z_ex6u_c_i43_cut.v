(* lin3xs6_z_ex6u_c_i43_cut: lin3ex6u_c_i43_cut WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3ex6u_c_i43_cut. *)
From L3 Require lin3e20_zone lin3e221_loop lin3e227_upper lin3e257_budget lin3e267_class lin3e27_geo lin3e288_reserve lin3e318_three lin3e34_tr lin3e38_lvl lin3e39_inst lin3e41_fin lin3e41_tow lin3e514_deficit lin3e525_tick lin3e555_order lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e659_bound lin3e664_prefix lin3e695_drop lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e725_tag lin3e93_sweep lin3e9_unit lin3ex6u_c_i37_row lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3h32_line lin3h36_four lin3h40_route lin3h48_s7 lin3h51_adm lin3h81_after lin3h97_scan lin3i37_row lin3i42_link lin3xs6_z_i42_link lin3i43_cut lin3xs6_z_i43_cut lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e27_geo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3e221_loop lin3e93_sweep lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e288_reserve lin3e525_tick.
From L3 Require Import lin3h36_four lin3h48_s7 lin3h51_adm lin3h40_route.
From L3 Require Import lin3i43_cut lin3xs6_z_i43_cut.
From L3 Require Import lin3ex6u_c_i43_cut.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation ka9 := (level 5).
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation d9 := (lin3e41_fin.d3K (level 5) 0 0 0).
Local Notation d5 := (lin3e267_class.d5K (level 5) 0 0 0).
Local Notation e6 := (towerD (level 5) 3 0 0 0).
Local Notation e7 := (towerD (level 5) 4 0 0 0).
Local Notation P4 := (Pnx up9).
Local Notation P5 := (Pnx (Pnx up9)).
Local Notation P6 := (Pnx (Pnx (Pnx up9))).
Local Notation P7 := (Pnx (Pnx (Pnx (Pnx up9)))).
Local Notation e3 := (e4 (level 5) 0).
Local Notation lv := lin3e34_tr.lvOf.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation firstL := lin3h48_s7.firstL.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation carriesR := lin3h40_route.carriesR.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation w8 := (towerD (level 5) 5 0 0 0).
Local Open Scope nat_scope.
Local Notation farT := lin3h81_after.farT.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation APz := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation pricesFit := lin3e725_tag.pricesFit.
Local Notation plainRow := lin3e725_tag.plainRow.
Local Notation guardsW := lin3h97_scan.guardsW.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation viable := lin3e664_prefix.viable.
Local Notation rapid := lin3e318_three.rapid.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Opaque lin3e573_order.valueAt.
Theorem rect_guard (d:ldat) (W:Z) (x:nat->Z) (U K i u m jT k:nat) mg (v:lin3e257_budget.fields)
 (fr:lin3f27_link.front) lo hi :
 rowRect d W x U K -> rapid d -> dlam d=lamT i -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d ->
 S (dh d)<=lin3e579_speed.speed i*(u-u/2) ->
 dP d mod 4=0 -> (forall y,(dlam d*y+dkap d) mod 4=3)%Z ->
 (tollL (dP d)<=lin3e570_row.rowPrice d (x O) u)%Z ->
 2<=u -> u<=S U -> u/2<=S K -> u<m ->
 (valueAt d (x O) (m-1) 0<=APz (dP d))%Z ->
 (jT+2<=u/2 /\ (tollL (dP d)<=valueAt d (x O) u jT)%Z) ->
 7<=k -> i<=k -> dP d=PL k (S i) -> dkap d=kapT k i -> 2*(8*k+64+8*i)<=u ->
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) ->
 lin3i42_link.botOKG (dP d) (FE,3) v ->
 Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+lin3f27_link.rowGrow d (x O) u m+3<=lin3e714_train.limit (dP d) ->
 lin3xs6_z_i42_link.rowGuardG mg d (x O) u m v (fr,3) lo hi /\
 0<savedCount d (x O) u (u/2) (m-u).
Proof.
 intros R Ra Li Lu Co Age P4 Rs Tl U2 HU HK UM Pos Two K7 I EP EK Ub R0 R1 Bg Lo Hi.
 pose proof (lin3ex6u_c_i37_row.rect_viable d W x U K R) as V.
 pose proof (lin3i37_row.marked_age d (x O) u i (proj1 V) Co Li Age) as Mk.
 pose proof (rect_prices d W x U K R Ra u P4 Rs U2 HU HK) as Pf.
 split.
 - eapply cut_guard;eassumption.
 - eapply cut_positive;eassumption.
Qed.

(* lin3yb7_cut (stage lin3yb7): lin3xs6_z_xe5_cut.cut_guard1 with the four lean facts at the date as premise (as lin3ya8_z_xt0_tall.tall_guard_lean); cut_guard1 is it with lin3i43_lean.lean_any.
   At an install that compiles lin3xs6_z_xe5_cut again it belongs into that file, cut_guard1 a corollary. *)
From L3 Require lin3xs6_z_xe5_cut lin3f56_lean.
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
From L3 Require lin3e663_drift lin3e663_rate lin3e695_turn lin3i43_root lin3i43_lean lin3e707_token lin3ex6u_c_i43_cut lin3xs6_z_ex6u_c_i43_cut lin3i43_cut lin3xs6_z_i43_cut.
From L3 Require Import lin3e35_kap lin3i43_cut lin3xs6_z_i43_cut.
From L3 Require Import lin3xe5_cut.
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
Section Cut.
Variables (d:ldat) (r:Z) (i u m jT:nat).
Hypothesis V : viable d r.
Hypothesis P4 : dP d mod 4=0.
Hypothesis Rs : (forall y,(dlam d*y+dkap d) mod 4=3)%Z.
Hypothesis Li : dlam d=lamT i.
Hypothesis Ra : rapid d.
Hypothesis Lu : lin3e695_drop.linedUp d.
Hypothesis Mk : lin3e695_turn.markedFrom d r u.
Hypothesis Tl : (tollL (dP d)<=lin3e570_row.rowPrice d r u)%Z.
Hypothesis Pf : pricesFit d r u (u/2).
Hypothesis U2 : 2<=u.
Hypothesis UM : u<m.
Hypothesis Pos : (valueAt d r (m-1) 0<=APz (dP d))%Z.
Hypothesis Two : jT+1<=u/2 /\ (tollL (dP d)<=valueAt d r u jT)%Z.
Theorem cut_guard_lean (k:nat) mg (v:lin3e257_budget.fields) (fr:lin3f27_link.front) lo hi :
 7<=k -> i<=k -> dP d=PL k (S i) -> (lin3f56_lean.clearOK d r u /\ lin3f27_link.paidOK d r u /\ lin3f27_link.midOK d r u /\ lin3f27_link.leanOK d r u) ->
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) ->
 lin3i42_link.botOKG (dP d) (FE,3) v ->
 Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+lin3f27_link.rowGrow d r u m+3<=lin3e714_train.limit (dP d) ->
 lin3xs6_z_i42_link.rowGuardG mg d r u m v (fr,3) lo hi.
Proof.
 intros K I EP Lean R0 R1 Bg Lo Hi. unfold lin3xs6_z_i42_link.rowGuardG. cbv zeta.
 destruct Lean as (_ & HA & HB & HC).
 assert (P128:128<=dP d).
 { rewrite EP. pose proof (lin3i43_lean.pl_grow k i) as G.
   pose proof (proj1 (lin3e707_token.large_scale k ltac:(lia))) as B. revert G. cbn [lin3e38_lvl.PL]. unfold Pnx,PK. lia. }
 pose proof (lin3xs6_z_xe5_cut.cut_positive d r u m jT V P4 Ra U2 UM Pos Two) as CP.
 split;[exact R0|]. split;[exact R1|]. split;[exact P128|].
 split;[intros _;exact (conj P128 (conj Lu (conj HA (conj HB HC))))|]. split;[exact (lin3xs6_z_xe5_cut.cut_layers1 d r i u m jT V P4 Rs Li Ra Lu Mk Tl Pf U2 UM Pos Two)|].
 split;[exact (lin3xs6_z_xe5_cut.cut_last d r u m jT V P4 Rs U2 UM Two)|].
 destruct (savedCount d r u (u/2) (m-u)) as [|c] eqn:Ec;[exfalso;lia|].
 split;[unfold lin3i42_link.gapsOKG;cbn [fst snd];destruct fr;auto|].
 split;[intros _;destruct fr;cbn;split;try reflexivity;discriminate|].
 split;[|exact (conj Lo Hi)].
 replace (m-u) with (S (m-1-u)) by lia. exact Bg.
Qed.
End Cut.


From L3 Require lin3e20_zone lin3e221_loop lin3e227_upper lin3e267_class lin3e288_reserve lin3e318_three lin3e34_tr lin3e39_inst lin3e41_fin lin3e41_tow lin3e514_deficit lin3e525_tick lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e583_block lin3e659_bound lin3e663_drift lin3e664_prefix lin3e665_align lin3e675_zero lin3e695_drop lin3e695_turn lin3e93_sweep lin3ex6u_c_h50_bridge lin3h32_line lin3h36_four lin3h40_route lin3h51_adm lin3i36_visit lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e288_reserve lin3e525_tick.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_four lin3h51_adm lin3h40_route.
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
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation carriesR := lin3h40_route.carriesR.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation w8 := (towerD (level 5) 5 0 0 0).
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation viable := lin3e664_prefix.viable.
Local Notation durable := lin3e665_align.durable.
Local Notation markedFrom := lin3e695_turn.markedFrom.
Local Notation linedUp := lin3e695_drop.linedUp.
Local Notation forced := lin3e663_drift.forced.
Local Notation fitsRow := lin3e675_zero.fitsRow.
Local Notation turnWindow := lin3e675_zero.turnWindow.
Local Notation rapid := lin3e318_three.rapid.
Local Notation compatible := lin3e579_class.compatible.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation rowFund := lin3e570_row.rowFund.
Local Notation routePaid := lin3e583_block.routePaid.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation cutsV := lin3i36_visit.cutsV.
Local Notation towerV := lin3i36_visit.towerV.
Theorem rect_viable e W x U K : rowRect e W x U K -> viable e (x 0%nat).
Proof.
 intro R. pose proof R as (D & RA & _ & Hl & HW & Hin & Hok & _).
 split;[exact D|]. split;[exact (proj1 RA)|]. split.
 - unfold lin3e573_order.capital. rewrite (lin3ex6u_c_h50_bridge.base_mass e W x U K R). exact HW.
 - pose proof (Hin 0%nat (Nat.le_0_l _)) as M.
   assert (M':lin3h32_line.massG e W (lin3h32_line.cfL (dlam e) 0 0) (x 0%nat)) by (rewrite lin3h32_line.cf_zero;exact M).
   exact (proj1 (proj1 (Hok 0%nat 0%nat (x 0%nat) ltac:(lia) (Nat.le_0_l _) (Nat.le_0_l _) M'))).
Qed.
Theorem tv_rect d W x U K l P g m M1 P' g' M :
 rowRect d W x U K -> P=dP d -> (forall v,(v<m)%nat -> g v=rowIn d (x 0%nat) v) -> (thirdDate M1<=m)%nat ->
 (8+4*M1<=U)%nat -> (4+2*M1<=K)%nat ->
 towerV l (Pnx (dP d)) (childClock d (x 0%nat)) M1 P' g' M -> towerV ((d,x 0%nat)::l) P g m P' g' M.
Proof.
 intros R EP Eg HM HU HK T.
 apply (lin3i36_visit.tv_cons d (x 0%nat) l P g m M1 P' g' M EP Eg (proj1 (proj2 R)) HM);[|exact T].
 intros j Hj. apply (lin3ex6u_c_h50_bridge.rect_paid d W x U K R j);clear - Hj HU HK;lia.
Qed.

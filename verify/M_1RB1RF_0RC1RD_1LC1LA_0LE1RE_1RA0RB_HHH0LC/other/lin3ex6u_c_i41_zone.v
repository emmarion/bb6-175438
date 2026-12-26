
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e267_class lin3e288_reserve lin3e34_tr lin3e41_fin lin3e41_tow lin3e514_deficit lin3e525_tick lin3e551_read lin3e565_seed lin3e570_chain lin3e570_ready lin3e570_row lin3e570_slots lin3e640_stop lin3e93_sweep lin3ex6u_c_i41_prices lin3h22_values lin3h32_line lin3h36_four lin3h40_route lin3h51_adm lin3h53_stack lin3i25_sizes lin3i27_grow lin3i31_tower lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3i41_bridge lin3i41_prices lin3i41_tenf lin3i41_zone lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e223_place lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e288_reserve lin3e525_tick lin3h22_values.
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
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation present := lin3e570_row.present.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation overRow := lin3e570_chain.overRow.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation stackOver := lin3h53_stack.stackOver.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation callV := lin3i36_line.callV.
Local Notation rowsOf := lin3i36_line.rowsOf.
Local Notation tcnt := lin3i37_bridge.tcnt.
Local Notation tieOK := lin3i37_bridge.tieOK.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation risenOver := lin3i41_bridge.risenOver.
Local Notation farTen := lin3i41_bridge.farTen.
Local Notation atTen := lin3e640_stop.atTen.
Local Notation numbers13 := lin3i37_inst.numbers13.
Local Notation start13 := lin3i37_inst.start13.
Local Notation refusal13 := lin3i37_inst.refusal13.
Local Notation tenFields := lin3i41_tenf.tenFields.
Local Notation irrTenF := lin3i41_tenf.irrTenF.
Local Notation feeRow := lin3i41_prices.feeRow.
Local Notation wordRow := lin3i41_prices.wordRow.
Local Notation noneRow := lin3i41_prices.noneRow.
Local Notation rowP := lin3i25_sizes.rowP.
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
Local Notation d2 := (lin3e41_fin.d3K (level 9) 21 21 0).
Local Notation ds := (dscG (level 9)).
Local Notation bT := (lin3i27_grow.baseT 9 d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level 9) 0).
Local Notation h5 := (3*4486).
Local Notation m5 := (4*h5+17).
Local Notation m4 := (4*m5+102).
Local Notation m3 := (4*m4+1458).
Local Notation m2 := (4*m3+(4*4837+4003)).
Local Notation lc13 := [(ds 0,bT 0,13*4^7-3);(ds 1,bT 1,13*4^6-3);(ds 2,bT 2,13*4^5-3)].
Local Notation lt13 := [(ds 3,bT 3,13*4^4-3);(ds 4,bT 4,13*4^3-3);(ds 5,bT 5,13*4^2-3);(ds 6,bT 6,13*4^1-3);(ds 7,bT 7,13*4^0-3)].
Local Notation qs13 := [1;1;1;2;0].
Local Notation C13 := (Pnx (lin3e223_place.upperP (level 9))).
From L3 Require Import lin3i41_zone.
Theorem pair_row f W x U K (R:lin3x17_row.rowRect f W x U K)
 (Hres:forall y:Z, ((dlam f*y+dkap f) mod 4=3)%Z) (HP4:dP f mod 4=0) r0 w :
 x 0=r0 -> 9<=U -> 4<=K -> lin3e551_read.visible w=tenFields f r0 -> pairRow f r0 w.
Proof.
 intros <- HU HK V.
 pose proof (lin3ex6u_c_i41_prices.kept_token f W x U K R Hres HP4 3 ltac:(lia) ltac:(change ((3+3)/2) with 3;lia)) as Tk.
 pose proof (lin3ex6u_c_i41_prices.guard_pair f W x U K R Hres HP4 _ 7 Tk ltac:(lia) ltac:(lia) ltac:(change (9/2) with 4;exact HK)) as GP.
 cbv zeta in GP. destruct GP as (A & B & C & D & E).
 unfold pairRow. cbv zeta. unfold lin3e570_slots.feeAt,lin3e570_slots.savedAt.
 split;[exact V|]. split;[exact HP4|]. split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[exact D|].
 split;[exact E|]. split;[exact Tk|].
 exact (lin3ex6u_c_i41_prices.rect_fit f W x U K R Hres HP4 10 ltac:(lia) ltac:(change (10/2) with 5;lia)).
Qed.

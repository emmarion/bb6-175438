
From L3 Require lin3e20_zone lin3e221_loop lin3e227_upper lin3e267_class lin3e288_reserve lin3e318_three lin3e34_tr lin3e39_inst lin3e41_fin lin3e41_tow lin3e514_deficit lin3e525_tick lin3e565_seed lin3e570_ready lin3e570_row lin3e579_class lin3e583_block lin3e584_row lin3e695_drop lin3e93_sweep lin3ex6u_c_h22_values lin3ex6u_c_h50_bridge lin3ex6u_c_i37_row lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate lin3h18_touch lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h40_route lin3h50_bridge lin3h51_adm lin3h52_tower lin3h53_stack lin3i27_grow lin3i31_tower lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3x15_pay lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e288_reserve lin3e525_tick lin3h17_e512_turn lin3h17_e546_gate lin3h18_touch lin3h22_values lin3h30_ladder.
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
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation routePaid := lin3e583_block.routePaid.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation cutsV := lin3i36_visit.cutsV.
Local Notation towerV := lin3i36_visit.towerV.
Local Notation callV := lin3i36_line.callV.
Local Notation callG := lin3i36_line.callG.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation lam3 := lin3e39_inst.lam3.
Local Notation kap3K := lin3e39_inst.kap3K.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation linedUp := lin3e695_drop.linedUp.
Local Notation compatible := lin3e579_class.compatible.
Local Notation rapid := lin3e318_three.rapid.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation profile := lin3e584_row.profile.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
From L3 Require Import lin3i37_inst.
Lemma call_input ka a b c u : 7<=ka<=ka -> RLt ka (4*S (S u)+3) ->
 lin3i36_line.callG (ka-4) u=rowIn (lin3e41_fin.d3K ka a b c) (@lin3h22_values.amountAt true ka 0) u.
Proof.
 intros K L. assert (El:level (ka-4)=ka) by (unfold level;lia).
 assert (S2:lin3x15_pay.anyDate ka 2) by (exact I).
 unfold lin3i36_line.callG. rewrite El.
 rewrite <-(amt_callG ka (2*u+4)).
 replace (2*u+4) with (2*S u+2) by lia. rewrite lin3h52_tower.amt_call.
 assert (L0:RLt ka (4*S (S 0)+3)) by (refine (@lin3h17_e546_cut.prior_limit true ka _ _ ltac:(lia) _ L);lia).
 pose proof (@lin3ex6u_c_h22_values.amount_value true ka u ltac:(lia) S2 L) as A.
 pose proof (@lin3ex6u_c_h22_values.amount_value true ka 0 ltac:(lia) S2 L0) as A0.
 apply (lin3h50_bridge.vL_inj lam3 (kap3K ka));[pose proof lin3h36_four.lam3_sixteen;lia|].
 unfold rowIn. change (dlam (lin3e41_fin.d3K ka a b c)) with (lamT 1). change (dkap (lin3e41_fin.d3K ka a b c)) with (kapT ka 1).
 rewrite <-lin3e41_fin.lam3_T,<-lin3e41_fin.kap3K_T.
 rewrite lin3h50_bridge.vL_input,A,A0.
 pose proof (lin3h30_ladder.wt_add 0 u) as W. cbn [Nat.add] in W. rewrite W. ring.
Qed.
Lemma tie_step d r h k q (l':rowsT) qs' P g u W x U K :
 lin3x17_row.rowRect d W x U K -> x 0=r -> P=dP d -> u=thirdDate h -> (forall i, g i=rowIn d r i) ->
 lin3i37_bridge.tcnt l' qs'=k -> q<=3 -> 8+4*(h+k)+q<=U -> 5+2*(h+k)<=K ->
 lin3i37_bridge.tieOK l' qs' (Pnx (dP d)) (childClock d r) h ->
 lin3i37_bridge.tieOK ((d,r,h)::l') (q::qs') P g u.
Proof.
 intros R E EP Eu Eg Ek Hq HU HK OK. subst r. cbn [lin3i37_bridge.tieOK tl hd]. rewrite Ek.
 split;[exact EP|]. split;[exact Eu|]. split;[exact Eg|]. split;[exact (proj1 (proj2 R))|].
 split;[intros i Hi;apply (lin3ex6u_c_h50_bridge.rect_paid d W x U K R i);clear - Hi HU HK;lia|].
 split;[exact Hq|]. split;[|exact OK].
 intros v Hv. unfold thirdDate in Hv. apply (lin3ex6u_c_h50_bridge.rect_fund d W x U K R v);[clear - Hv HU Hq;lia|].
 assert (Hv':v<=4*(h+k)+11) by (clear - Hv Hq;lia).
 apply (Nat.le_trans _ ((4*(h+k)+11)/2));[apply Nat.Div0.div_le_mono;exact Hv'|].
 replace (4*(h+k)+11) with (1+(2*(h+k)+5)*2) by (clear;lia). rewrite Nat.div_add by (clear;lia).
 change (1/2) with 0. clear - HK. lia.
Qed.
Local Notation d2 := (lin3e41_fin.d3K (level 9) 21 21 0).
Local Notation ds := (dscG (level 9)).
Local Notation bT := (lin3i27_grow.baseT 9 d2 ds).
Local Notation lowD := (lin3i27_grow.lowD d2 ds).
Local Notation lowR := (lin3i27_grow.lowR 9 d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level 9) 0).
Local Notation h5 := (3*4486).
Local Notation m5 := (4*h5+17).
Local Notation m4 := (4*m5+102).
Local Notation m3 := (4*m4+1458).
Local Notation m2 := (4*m3+(4*4837+4003)).
Lemma tv_rect' d r W x U K l P g m M1 P' g' M :
 lin3x17_row.rowRect d W x U K -> x 0=r -> P=dP d -> (forall v, v<m -> g v=rowIn d r v) -> thirdDate M1<=m ->
 8+4*M1<=U -> 4+2*M1<=K ->
 towerV l (Pnx (dP d)) (childClock d r) M1 P' g' M -> towerV ((d,r)::l) P g m P' g' M.
Proof. intros R E. subst r. exact (lin3ex6u_c_i37_row.tv_rect d W x U K l P g m M1 P' g' M R). Qed.
Local Notation cutsK := lin3i38_kept.cutsK.
Local Notation cutFields := lin3i38_kept.cutFields.
Lemma call_amount ka a b c u : 7<=ka -> RLt ka (4*S (S u)+3) ->
 callAmount ka (2*u+4) (@lin3h17_e512_turn.refund true ka (2*u+4-2))=
 rowIn (lin3e41_fin.d3K ka a b c) (@lin3h22_values.amountAt true ka 0) u.
Proof.
 intros K L.
 assert (S2:lin3x15_pay.anyDate ka 2) by (exact I).
 rewrite <-(amt_callG ka (2*u+4)).
 replace (2*u+4) with (2*S u+2) by lia. rewrite lin3h52_tower.amt_call.
 assert (L0:RLt ka (4*S (S 0)+3)) by (refine (@lin3h17_e546_cut.prior_limit true ka _ _ ltac:(lia) _ L);lia).
 pose proof (@lin3ex6u_c_h22_values.amount_value true ka u ltac:(lia) S2 L) as A.
 pose proof (@lin3ex6u_c_h22_values.amount_value true ka 0 ltac:(lia) S2 L0) as A0.
 apply (lin3h50_bridge.vL_inj lam3 (kap3K ka));[pose proof lin3h36_four.lam3_sixteen;lia|].
 unfold rowIn. change (dlam (lin3e41_fin.d3K ka a b c)) with (lamT 1). change (dkap (lin3e41_fin.d3K ka a b c)) with (kapT ka 1).
 rewrite <-lin3e41_fin.lam3_T,<-lin3e41_fin.kap3K_T.
 rewrite lin3h50_bridge.vL_input,A,A0.
 pose proof (lin3h30_ladder.wt_add 0 u) as W. cbn [Nat.add] in W. rewrite W. ring.
Qed.

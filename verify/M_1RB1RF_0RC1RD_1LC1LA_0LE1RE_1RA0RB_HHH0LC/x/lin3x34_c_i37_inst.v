From L3 Require lin3e20_zone lin3e221_loop lin3e39_inst lin3e41_fin lin3e41_tow lin3e565_seed lin3e570_ready lin3e570_row lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate lin3h18_touch lin3h22_values lin3h30_ladder lin3h36_four lin3h50_bridge lin3h52_tower lin3h53_stack lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3x15_pay lin3x17_row lin3x34_c_h22_values lin3x34_c_h50_bridge lin3x34_c_i37_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3h17_e512_turn lin3h17_e546_gate lin3h18_touch lin3h22_values lin3h30_ladder.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_four.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation towerV := lin3i36_visit.towerV.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation lam3 := lin3e39_inst.lam3.
Local Notation kap3K := lin3e39_inst.kap3K.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
From L3 Require Import lin3i37_inst.
Lemma call_input ka a b c u : 7<=ka<=166 -> RLt ka (4*S (S u)+3) ->
 lin3i36_line.callG (ka-4) u=rowIn (lin3e41_fin.d3K ka a b c) (@lin3h22_values.amountAt true ka 0) u.
Proof.
 intros K L. assert (El:level (ka-4)=ka) by (unfold level;lia).
 assert (S2:lin3x15_pay.anyDate ka 2) by (exact I).
 unfold lin3i36_line.callG. rewrite El.
 rewrite <-(amt_callG ka (2*u+4)).
 replace (2*u+4) with (2*S u+2) by lia. rewrite lin3h52_tower.amt_call.
 assert (L0:RLt ka (4*S (S 0)+3)) by (refine (@lin3h17_e546_cut.prior_limit true ka _ _ ltac:(lia) _ L);lia).
 pose proof (@lin3x34_c_h22_values.amount_value true ka u ltac:(lia) S2 L) as A.
 pose proof (@lin3x34_c_h22_values.amount_value true ka 0 ltac:(lia) S2 L0) as A0.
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
 split;[intros i Hi;apply (lin3x34_c_h50_bridge.rect_paid d W x U K R i);clear - Hi HU HK;lia|].
 split;[exact Hq|]. split;[|exact OK].
 intros v Hv. unfold thirdDate in Hv. apply (lin3x34_c_h50_bridge.rect_fund d W x U K R v);[clear - Hv HU Hq;lia|].
 assert (Hv':v<=4*(h+k)+11) by (clear - Hv Hq;lia).
 apply (Nat.le_trans _ ((4*(h+k)+11)/2));[apply Nat.Div0.div_le_mono;exact Hv'|].
 replace (4*(h+k)+11) with (1+(2*(h+k)+5)*2) by (clear;lia). rewrite Nat.div_add by (clear;lia).
 change (1/2) with 0. clear - HK. lia.
Qed.
Lemma tv_rect' d r W x U K l P g m M1 P' g' M :
 lin3x17_row.rowRect d W x U K -> x 0=r -> P=dP d -> (forall v, v<m -> g v=rowIn d r v) -> thirdDate M1<=m ->
 8+4*M1<=U -> 4+2*M1<=K ->
 towerV l (Pnx (dP d)) (childClock d r) M1 P' g' M -> towerV ((d,r)::l) P g m P' g' M.
Proof. intros R E. subst r. exact (lin3x34_c_i37_row.tv_rect d W x U K l P g m M1 P' g' M R). Qed.
Lemma call_amount ka a b c u : 7<=ka -> RLt ka (4*S (S u)+3) ->
 callAmount ka (2*u+4) (@lin3h17_e512_turn.refund true ka (2*u+4-2))=
 rowIn (lin3e41_fin.d3K ka a b c) (@lin3h22_values.amountAt true ka 0) u.
Proof.
 intros K L.
 assert (S2:lin3x15_pay.anyDate ka 2) by (exact I).
 rewrite <-(amt_callG ka (2*u+4)).
 replace (2*u+4) with (2*S u+2) by lia. rewrite lin3h52_tower.amt_call.
 assert (L0:RLt ka (4*S (S 0)+3)) by (refine (@lin3h17_e546_cut.prior_limit true ka _ _ ltac:(lia) _ L);lia).
 pose proof (@lin3x34_c_h22_values.amount_value true ka u ltac:(lia) S2 L) as A.
 pose proof (@lin3x34_c_h22_values.amount_value true ka 0 ltac:(lia) S2 L0) as A0.
 apply (lin3h50_bridge.vL_inj lam3 (kap3K ka));[pose proof lin3h36_four.lam3_sixteen;lia|].
 unfold rowIn. change (dlam (lin3e41_fin.d3K ka a b c)) with (lamT 1). change (dkap (lin3e41_fin.d3K ka a b c)) with (kapT ka 1).
 rewrite <-lin3e41_fin.lam3_T,<-lin3e41_fin.kap3K_T.
 rewrite lin3h50_bridge.vL_input,A,A0.
 pose proof (lin3h30_ladder.wt_add 0 u) as W. cbn [Nat.add] in W. rewrite W. ring.
Qed.

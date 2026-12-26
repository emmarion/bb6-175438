From L3 Require lin3e223_place lin3e230_cost lin3e255_tick lin3e257_measured lin3e259_index lin3e27_geo lin3e288_class lin3e288_reserve lin3e302_pure lin3e38_fin lin3e38_k2 lin3e39_inst lin3e39_link lin3e41_fin lin3e41_tow lin3e42_fast lin3e530_ledger lin3e534_land lin3e549_error lin3e549_fee lin3e549_field lin3e549_four lin3e549_weight lin3e551_gap lin3e570_row lin3e578_head lin3e669_align lin3h15_base lin3h15_e504_hist lin3h15_e505_pay lin3h16_e512_turn lin3h17_e512_turn lin3h17_e515_fund lin3h17_e546_cut lin3h17_e546_gate lin3h17_e549_bounds lin3h17_e557_band lin3h18_touch lin3h20_admt lin3h22_values lin3h30_ladder lin3h36_four lin3h50_bridge lin3h52_tower lin3h70_root lin3i37_inst lin3x34_c_h18_call.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3h15_base lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h17_e557_band lin3e42_fast lin3e255_tick lin3e288_class lin3e549_four lin3e549_weight lin3e549_fee lin3e549_error lin3e549_field lin3e534_land lin3e41_fin lin3e39_inst lin3e530_ledger lin3e257_measured lin3e39_link lin3e38_fin lin3e259_index lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h15_e505_pay lin3h16_e512_turn lin3h17_e512_turn lin3h17_e515_fund lin3h17_e546_cut lin3h17_e546_gate lin3h17_e549_bounds.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K due lin3e257_exit.exitR.
From L3 Require Import lin3h22_values lin3e230_cost lin3e288_reserve.
Section Line.
Context {LINE_ : Line}.
Local Notation starting_at := (@lin3h17_e549_bounds.starting_at LINE_).
Local Notation dated_bounds := (@lin3h17_e549_bounds.dated_bounds LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation refund_rich := (@lin3x34_c_h18_call.refund_rich LINE_).
Local Notation priced_cycle := (@lin3h20_admt.priced_cycle LINE_).
Local Notation core0_next := (@lin3h20_admt.core0_next LINE_).
Lemma pay_floorL ka C m : 7<=ka -> m<=C -> 2<=C -> (0<=exitPay ka C m)%Z.
Proof.
 intros K M L. destruct (lin3h70_root.bottom_readyL LINE_ ka K) as [V _].
 rewrite <-(@lin3h15_e505_pay.mark_out LINE_ ka _ _ ltac:(lia)),<-(@lin3h70_root.bottom_priceL LINE_ ka _ _ ltac:(lia)).
 pose proof (lin3e669_align.floor_value _ _ C m V M) as X. pose proof (proj1 V) as (_ & _ & _ & LO & _). lia.
Qed.
Lemma over_cycleL ka u G :
 7<=ka -> rootLimit ka (4*S (S u)+2) -> rich (upperP ka) G -> cycleReady (lowD ka 3) (lin3h20_admt.core0 ka u) G.
Proof.
 intros K L T.
 split;[apply root_ok;lia|]. split;[exact (regA_PL ka 1 ltac:(lia))|].
 split;[apply (priced_cycle ka u (4*S (S u)+2) ltac:(lia));[lia|exact L]|].
 rewrite <-core0_next. split;[|exact T].
 destruct (markers_four (S (S u))) as (I & J & M & N).
 destruct (cycle_payments lam2 (kap2K ka) (due ka 0) ltac:(unfold lam2;lia) (4*S u+3) (2*S u+1) ltac:(lia)) as (A & B & C & D & _).
 unfold payable4. cbv zeta.
 change (0<=reG lam2 (kap2K ka) (lin3h20_admt.core0 ka (S u)) /\ 0<=rbG lam2 (kap2K ka) (lin3h20_admt.core0 ka (S u))<=M2K ka /\
    0<=rcG lam2 (kap2K ka) (lin3h20_admt.core0 ka (S u)) /\ 0<=rdG lam2 (kap2K ka) (lin3h20_admt.core0 ka (S u)))%Z.
 unfold lin3h20_admt.core0. rewrite <-A,<-B,<-C,<-D. set (R:=4*S (S u)+2) in *.
 replace (S (4*S u+3)) with (4*S (S u)) by lia.
 split;[exact (proj1 (dated_bounds ka (4*S (S u)) R (S (2*S u+1)) ltac:(lia) ltac:(unfold R;lia) L ltac:(lia)))|].
 replace (S (4*S (S u))) with (4*S (S u)+1) by lia.
 split;[exact (dated_bounds ka (4*S (S u)+1) R (S (S (2*S u+1))) ltac:(lia) ltac:(unfold R;lia) L ltac:(lia))|].
 replace (S (4*S (S u)+1)) with (4*S (S u)+2) by lia.
 split;[exact (proj1 (dated_bounds ka (4*S (S u)+2) R (S (S (2*S u+1))) ltac:(lia) ltac:(unfold R;lia) L ltac:(unfold R in *;lia)))|].
 unfold passAt. rewrite starting_at by lia.
 change (0<=exitPay ka (S (4*S (S u)+2)) (S (S (S (2*S u+1)))))%Z. apply pay_floorL;lia.
Qed.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K lin3e237_amount.budget3 lin3e504_age.aged.
Lemma over_massL ka u : (7<=ka)%nat -> rootLimit ka (4*S (S u)+2) ->
 vL lam3 (kap3K ka) (amountAt ka u)=factor (upperP ka) lam2*vL lam2 (kap2K ka) (lin3h20_admt.core0 ka u).
Proof.
 intros K L. assert (K6:(6<=ka)%nat) by lia.
 assert (E:amountAt ka u=toRow (lowD ka 3) (nextCore (lowD ka 3) (lin3h20_admt.core0 ka u)) (paidGap (lowD ka 3) (lin3h20_admt.core0 ka u))).
 { rewrite <-(core0_next ka u),<-(lin3h20_admt.refund_core ka u K6). exact (lin3h20_admt.amount_row ka (S u) (refund ka (2*u+2)) K6). }
 assert (R:rich (upperP ka) (paidGap (lowD ka 3) (lin3h20_admt.core0 ka u))).
 { rewrite <-(lin3h20_admt.refund_core ka u K6). apply (refund_rich ka (2*u+2) K I).
   exact (prior_limit ka (2*(2*u+2)+3) (4*S (S u)+2) K6 ltac:(lia) L). }
 pose proof (over_cycleL ka u _ K L R) as C.
 pose proof (ordinary_mass _ _ _ C (lin3e551_gap.restored_token _ _ R)) as M.
 rewrite <-E,lin3e578_head.as_upper in M. exact M.
Qed.
Local Open Scope nat_scope.
Theorem over_thirdL ka u : 7<=ka -> rootLimit ka (4*S (S u)+2) ->
 (0<=thirdGap (upperP ka) (far ka (2*S u+2) (refund ka (2*u+2))))%Z.
Proof.
 intros K L. assert (K6:6<=ka) by lia.
 assert (R:rich (upperP ka) (refund ka (2*u+2))).
 { apply (refund_rich ka (2*u+2) K I). exact (prior_limit ka (2*(2*u+2)+3) (4*S (S u)+2) K6 ltac:(lia) L). }
 rewrite far_save.
 pose proof (@lin3h17_e557_band.actual_range LINE_ ka (2*(2*S u+2)) (2*S u+2) (4*S (S u)+2) K6 ltac:(lia) L
   ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as [A _].
 pose proof (@lin3h17_e557_band.actual_range LINE_ ka (2*(2*S u+2)+1) (S (2*S u+2)) (4*S (S u)+2) K6 ltac:(lia) L
   ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia)) as [_ B].
 pose proof (max_width _ (root_ok ka 0 0 0 ltac:(lia))) as M. change (4*M2K ka<=4^Z.of_nat (upperP ka))%Z in M.
 apply rich_gap;[exact (regA_PL ka 1 ltac:(lia))|exact R|exact A|lia].
Qed.
End Line.
Local Open Scope nat_scope.
Theorem over_amountL ka a b c u : 7<=ka -> @lin3h17_e546_gate.rootLimit true ka (4*S (S u)+2) ->
 lin3h18_touch.callAmount ka (2*u+4) (@lin3h17_e512_turn.refund true ka (2*u+4-2))=
 lin3e570_row.rowIn (lin3e41_fin.d3K ka a b c) (@lin3h22_values.amountAt true ka 0) u.
Proof.
 intros K L.
 rewrite <-(lin3i37_inst.amt_callG ka (2*u+4)).
 replace (2*u+4) with (2*S u+2) by lia. rewrite lin3h52_tower.amt_call.
 assert (L0:@lin3h17_e546_gate.rootLimit true ka (4*S (S 0)+2)) by (refine (@lin3h17_e546_cut.prior_limit true ka _ _ ltac:(lia) _ L);lia).
 pose proof (@over_massL true ka u K L) as A. pose proof (@over_massL true ka 0 K L0) as A0.
 rewrite core_mass in A,A0 by lia.
 apply (lin3h50_bridge.vL_inj lam3 (kap3K ka));[pose proof lin3h36_four.lam3_sixteen;lia|].
 unfold lin3e570_row.rowIn. change (dlam (lin3e41_fin.d3K ka a b c)) with (lin3e39_inst.lamT 1). change (dkap (lin3e41_fin.d3K ka a b c)) with (lin3e39_inst.kapT ka 1).
 rewrite <-lin3e41_fin.lam3_T,<-lin3e41_fin.kap3K_T.
 rewrite lin3h50_bridge.vL_input,A,A0.
 pose proof (lin3h30_ladder.wt_add 0 u) as W. cbn [Nat.add] in W. rewrite W. ring.
Qed.

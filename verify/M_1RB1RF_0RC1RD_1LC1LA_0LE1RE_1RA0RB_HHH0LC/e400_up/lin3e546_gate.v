From L3 Require lin3e20_zone lin3e223_place lin3e255_tick lin3e259_index lin3e27_geo lin3e34_tr lin3e38_fin lin3e38_k2 lin3e503_direct lin3e504_class lin3e504_hist lin3e505_clock lin3e505_pay lin3e525_pass lin3e525_plan lin3e525_tick lin3e540_touch lin3e544_head lin3e546_all lin3e546_band.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e34_tr lin3e223_place.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Opaque lin3e190_merge.mass lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e230_cost.thirdGap lin3e366_drop.nextD lin3e366_drop.billD.
Local Open Scope nat_scope.
Local Opaque lin3e529_send.pricePair lin3e529_send.paidOut lin3e280_gap.coin lin3e258_forecast.forecast bigToken lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Transparent lin3e529_send.paidOut.
Local Opaque lin3e529_rows.quote.
From L3 Require Import lin3e503_direct lin3e38_fin lin3e255_tick lin3e504_hist lin3e504_class lin3e505_pay lin3e505_clock lin3e525_pass lin3e525_tick lin3e525_plan.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR due lin3e257_div.token lin3e257_div.bill lin3e507_seq.fee lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast lin3e280_gap.coin lin3e529_rows.quote.
Local Opaque lin3e512_turn.refund lin3e512_range.payout.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e529_rows.quote lin3e258_forecast.forecast.
From L3 Require Import lin3e259_index lin3e27_geo.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e271_full.train_cost lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
From L3 Require Import lin3e540_touch.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e38_k2 lin3e504_hist lin3e505_pay.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque kap2K c2K.
From L3 Require Import lin3e546_band lin3e544_head lin3e546_all.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition rootLimit ka Q :=
 let m:=markerAt 2 Q in let V:=vL lam2 (kap2K ka) in
 (muL lam2^Z.of_nat m * (lam2^Z.of_nat Q * V (due ka 0))
     <= lam2^Z.of_nat m * V (M2K ka))%Z.
Theorem limit_iff ka Q : 6<=ka ->
 (rootLimit ka Q <-> fitsLast ka Q (markerAt 2 Q)).
Proof.
 intro K. assert (M:markerAt 2 Q<=Q) by
   (unfold markerAt;pose proof (Nat.Div0.mul_div_le (Q+1) 2);lia).
 rewrite <-(cap_last _ _ _ K M).
 unfold capS,writes. rewrite length_map,length_seq.
 pose proof (due_mass ka Q 0 K) as E. rewrite Nat.add_0_r in E. rewrite E.
 reflexivity.
Qed.
Definition rootTests ka Q rs (a:option N) :=
 let P:=upperP ka in let r:=atDate ka Q in
 (forall i j k, budgeted (root ka i j k) r rs) /\
 match a with
 | Some _ => merge_test P (D02K ka) (lastPaid P r rs)
 | None => True
 end.
Theorem exact_payments ka Q rs G a b t :
 6<=ka -> rootShape ka Q (lvOf (upperP ka) (rs,G,a,b)::t) ->
 (rootTests ka Q rs a <-> rootLimit ka Q).
Proof.
 intros K I. destruct (read_root _ _ _ _ _ _ _ I) as [E O].
 pose proof (proj2 O) as X. change (length rs=markerAt 2 Q) in X.
 pose proof (old_enough _ _ O) as M. change (length rs<=Q) in M.
 unfold rootTests,atDate. rewrite <-amount_at,E,limit_iff,<-X by assumption.
 split.
 - intros [B _]. exact (must_fit _ _ _ _ _ _ K M (B 0 0 0)).
 - intro H. destruct (all_dates _ _ _ _ _ _ K H O) as [L F]. split.
   + assert (U:4<=upperP ka) by (unfold upperP,Pnx;lia).
     intros i j k. exact (conj (root_ok ka i j k ltac:(lia)) (conj U (lower_tested _ _ _ _ _ U L))).
   + destruct a;[|constructor]. unfold lastPaid. rewrite last_out by assumption. exact F.
Qed.

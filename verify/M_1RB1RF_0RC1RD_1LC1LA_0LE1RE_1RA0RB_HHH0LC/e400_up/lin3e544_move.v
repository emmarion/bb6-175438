From L3 Require lin3e223_place lin3e281_clear lin3e34_tr lin3e41_cyc lin3e41_tow lin3e525_tick lin3e526_child lin3e540_touch lin3e544_head lin3e544_write.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr lin3e41_tow lin3e223_place lin3e281_clear.
Local Open Scope nat_scope.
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
From L3 Require Import lin3e525_tick lin3e526_child.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e507_seq.fee lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast lin3e280_gap.coin lin3e529_rows.quote.
Local Opaque lin3e512_turn.refund lin3e512_range.payout.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e529_rows.quote lin3e258_forecast.forecast.
From L3 Require Import lin3e41_cyc.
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
From L3 Require Import lin3e544_head lin3e544_write.
Local Open Scope nat_scope.
Theorem root_rise ka Q P z w :
 6<=ka -> P=upperP ka -> Rise P (atDate ka Q) z w ->
 rootShape ka Q z -> rootShape ka (S Q) w.
Proof.
 intros K E A. remember (atDate ka Q) as r eqn:R.
 destruct A as [P r L M V|f r rs G b t H F|f r rs g t H F T|f r rs g gf t u H F T L A];subst r.
 - intros (rs & G & a & b & t & X & _). discriminate.
 - pose proof (proj2 (budget_solid _ _ _ H)) as B. rewrite E in B |- *.
   intro I. exact (write_place ka Q rs G b t _ _ t K I B).
 - pose proof (proj2 (budget_solid _ _ _ H)) as B. rewrite E in B |- *.
   intro I. unfold mgS. eapply (write_drop ka Q rs _ g None t);[exact K|exact I|exact B].
 - pose proof (proj2 (budget_solid _ _ _ H)) as B. rewrite E in B |- *.
   intro I. exact (write_drop ka Q rs _ g (Some gf) t _ 0%N u K I B).
Qed.
Lemma charge_write ka Q f rs G g gf t u y :
 6<=ka -> dP f=upperP ka ->
 charged f (atDate ka Q) rs G g gf ->
 rootShape ka Q (lvOf (dP f) (rs,G,Some g,Some gf)::t) ->
 rootShape ka (S Q) (lvOf (dP f) (empty_row f (atDate ka Q) (rs,G,Some g,Some gf) y)::u).
Proof.
 intros K E ((H & _) & _) I. pose proof (proj2 (budget_solid _ _ _ H)) as B.
 unfold empty_row. rewrite E in B,I |- *.
 exact (write_drop ka Q rs G g (Some gf) t _ 0%N u K I B).
Qed.

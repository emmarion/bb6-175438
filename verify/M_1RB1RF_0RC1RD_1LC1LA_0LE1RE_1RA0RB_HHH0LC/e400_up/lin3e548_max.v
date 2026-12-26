From L3 Require lin3e223_place lin3e255_tick lin3e259_index lin3e34_tr lin3e38_fin lin3e41_tow lin3e504_class lin3e504_hist lin3e504_update lin3e505_clock lin3e525_plan lin3e525_tick lin3e540_touch lin3e544_head lin3e546_gate.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr lin3e41_tow lin3e223_place.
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
From L3 Require Import lin3e38_fin lin3e255_tick lin3e504_hist lin3e504_class lin3e504_update lin3e505_clock lin3e525_tick lin3e525_plan.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR due lin3e257_div.token lin3e257_div.bill lin3e507_seq.fee lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast lin3e280_gap.coin lin3e529_rows.quote.
Local Opaque lin3e512_turn.refund lin3e512_range.payout.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e529_rows.quote lin3e258_forecast.forecast.
From L3 Require Import lin3e259_index.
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
From L3 Require Import lin3e504_hist.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e544_head lin3e546_gate.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma max_compare f g : LvD f -> LvD g -> dP f=dP g ->
 (dD0 g+4*dM f<=4^Z.of_nat (dP g))%Z.
Proof.
 intros (_ & _ & _ & _ & _ & _ & E & _ & _ & _ & T & _)
   (_ & _ & _ & _ & _ & _ & F & _) H.
 rewrite F,<-H,<-E. exact T.
Qed.
Lemma root_max ka f : 6<=ka -> LvD f -> dP f=upperP ka ->
 (dM f<=M2K ka)%Z.
Proof.
 intros K F E. pose proof (max_compare f (root ka 0 0 0) F
   (root_ok ka 0 0 0 ltac:(lia)) E) as A.
 change (D02K ka+4*dM f<=4^Z.of_nat (upperP ka))%Z in A.
 unfold M2K,D02K,upperP in *. lia.
Qed.
Lemma any_budget ka Q f rs G a b t :
 6<=ka -> dP f=upperP ka -> budgeted f (atDate ka Q) rs ->
 rootShape ka Q (lvOf (dP f) (rs,G,a,b)::t) ->
 rootLimit ka Q.
Proof.
 intros K P (F & _ & _ & B) X. rewrite P in B,X.
 destruct (read_root _ _ _ _ _ _ _ X) as [E O].
 pose proof (old_enough _ _ O) as M. change (length rs<=Q) in M.
 pose proof (proj2 O) as T. change (length rs=markerAt 2 Q) in T.
 apply (proj2 (limit_iff _ _ K)). rewrite <-T.
 unfold atDate in B. rewrite <-amount_at,E,rewrite_row in B by assumption.
 unfold writes in B. rewrite Forall_map,Forall_forall in B.
 assert (J:In (length rs) (seq 0 (S (length rs)))) by (apply in_seq;lia).
 pose proof (proj2 (proj1 (B _ J))) as U. rewrite written_value in U by lia.
 exact (Z.le_trans _ _ _ U (root_max _ _ K F P)).
Qed.

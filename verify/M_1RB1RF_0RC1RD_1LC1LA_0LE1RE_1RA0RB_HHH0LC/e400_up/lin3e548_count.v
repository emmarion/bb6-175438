From L3 Require lin3e137_cnt lin3e221_loop lin3e221_next lin3e224_margin lin3e227_start lin3e525_relay lin3e540_blocks lin3e540_entry lin3e544_align lin3e546_gate lin3e547_bounds lin3e547_unit lin3e548_required lin3e83_law lin3e92_crossz.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e525_relay.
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
Local Opaque lin3e529_send.pricePair lin3e529_send.paidOut lin3e280_gap.coin lin3e258_forecast.forecast lin3e223_place.bigToken lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Transparent lin3e529_send.paidOut.
Local Opaque lin3e529_rows.quote.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e507_seq.fee lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast lin3e280_gap.coin lin3e529_rows.quote.
Local Opaque lin3e512_turn.refund lin3e512_range.payout.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e529_rows.quote lin3e258_forecast.forecast.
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
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4.
From L3 Require Import lin3e540_blocks lin3e227_start lin3e540_entry.
Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e544_align.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e544_align lin3e546_gate lin3e92_crossz lin3e83_law lin3e548_required lin3e547_unit lin3e547_bounds lin3e137_cnt lin3e224_margin lin3e221_next.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma psize k : 6<=k -> (3000+1000*Z.of_nat k<=pK k)%Z.
Proof.
 intro K. pose proof (uK_l k ltac:(lia)) as U. unfold uK in U. rewrite pK_l.
 assert (H:(12000+3000*Z.of_nat k<=23*4^Z.of_nat k)%Z).
 { clear U. induction K as [|k K IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
 lia.
Qed.
Lemma stack_size n :
 let k:=level n in
 (pK k-2*Z.of_nat k-8<=4*Z.of_nat (cntA (S n) false))%Z.
Proof.
 intro k. pose proof (kL_closed (S n)) as L.
 pose proof (uK_l k ltac:(unfold k,level;lia)) as U. unfold uK in U. rewrite pK_l.
 replace (Z.of_nat k) with (Z.succ (Z.of_nat (S n+2))) in U by (unfold k,level;lia).
 rewrite Z.pow_succ_r in U by lia.
 unfold cntA. destruct (Nat.even (S n));unfold k,level in *;lia.
Qed.
Theorem ceiling_count n q :
 let k:=level n in 6<=k -> rootLimit k q ->
 8*(36+8*S q)<7*cntA (S n) false /\ roomAt n (S q).
Proof.
 intros k K L. pose proof (stack_size n) as X. fold k in X.
 pose proof (psize k K) as H.
 assert (D:(slow q+2*Z.of_nat k+162<pK k)%Z).
 { destruct (lt_dec 0 q).
   - apply Z.lt_nge. intro A. exact (late_date k q K l A L).
   - unfold slow. lia. }
 unfold slow in D. unfold roomAt,margin,smallIndex. fold k. lia.
Qed.
Theorem reserve_for_room n q j a e w :
 let k:=level n in 6<=k ->
 schedule k 0 (S q) true (firstHeight k) (zStart k j) a e w ->
 8*(36+8*S q)<7*cntA (S n) false /\ roomAt n (S q).
Proof.
 intros k K T.
 exact (ceiling_count n q K (scheduled_limit _ _ _ _ _ _ _ _ _ K (root_seed k j) T)).
Qed.

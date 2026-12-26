From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e525_depth lin3e525_relay lin3e540_touch lin3e540_visit lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e525_relay lin3e525_depth.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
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
From L3 Require Import lin3e540_touch lin3e540_visit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Fixpoint schedule ka Q q a p z b e w : Prop :=
 match q with
 | 0=>a=b /\ p=e /\ z=w
 | S j=>exists t h u, visit ka Q a p z t h u /\ schedule ka (S Q) j t h u b e w
 end.
Lemma last_height ka Q q a p z b e w :
 schedule ka Q q a p z b e w -> p<=e.
Proof.
 revert Q a p z. induction q as [|q IH];intros Q a p z.
 - intros (_ & -> & _). lia.
 - intros (t & h & u & V & T).
   exact (Nat.le_trans _ _ _ (order_visit _ _ _ _ _ _ _ _ V) (IH _ _ _ _ T)).
Qed.
Lemma split_schedule ka Q q j a p z b e w :
 schedule ka Q (q+j) a p z b e w ->
 exists t h u, schedule ka Q q a p z t h u /\ schedule ka (Q+q) j t h u b e w.
Proof.
 revert Q a p z. induction q as [|q IH];intros Q a p z.
 - rewrite Nat.add_0_r. intro H. exists a,p,z. split;[repeat split|exact H].
 - intros (v & f & s & V & T).
   destruct (IH _ _ _ _ T) as (t & h & u & X & Y).
   exists t,h,u. split;[|rewrite Nat.add_succ_r;exact Y].
   exists v,f,s. exact (conj V X).
Qed.
Definition FundedBlock q :=
 forall n Fb i Q a p z b e w c,
 roomAt n (Q+q-1) -> e+3<=i -> schedule (level n) Q q a p z b e w ->
 stage n Fb i Q a p z c ->
 exists dst, c -[tm]->+ dst /\ stage n Fb i (Q+q) b e w dst.
Lemma one_visit : FundedBlock 1.
Proof.
 intros n Fb i Q a p z b e w c Room Cap (t & h & u & V & -> & -> & ->).
 replace (Q+1-1) with Q in Room by lia. rewrite Nat.add_1_r.
 exact (visit_step n Fb i Q a p z b e w c Room Cap V).
Qed.
Theorem append_visits q j : 1<=q -> 1<=j ->
 FundedBlock q -> FundedBlock j -> FundedBlock (q+j).
Proof.
 intros L U F G n Fb i Q a p z b e w c Room Cap S0 I.
 destruct (split_schedule _ _ q j _ _ _ _ _ _ S0) as (t & h & u & X & Y).
 pose proof (last_height _ _ _ _ _ _ _ _ _ Y) as M.
 destruct (F n Fb i Q a p z t h u c (earlier_room n (Q+q-1) (Q+(q+j)-1) ltac:(lia) Room) ltac:(lia) X I)
   as (mid & P & A).
 rewrite Nat.add_assoc in Room |- *.
 destruct (G n Fb i (Q+q) t h u b e w mid Room Cap Y A) as (dst & R & B).
 exists dst. exact (conj (progress_trans _ _ _ _ P R) B).
Qed.
Theorem funded_blocks q : 1<=q -> FundedBlock q.
Proof.
 intro L. induction L;[exact one_visit|].
 rewrite <-Nat.add_1_r. exact (append_visits _ 1 L (le_n _) IHL one_visit).
Qed.

From L3 Require lin3e223_place lin3e299_loose lin3e41_tow lin3e525_tick lin3e526_child lin3e540_blocks lin3e540_cross lin3e540_touch lin3e540_visit lin3e544_head lin3e544_restore lin3e546_gate lin3e548_max.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e223_place.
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
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e271_full.train_cost lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue.
From L3 Require Import lin3e299_loose.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
From L3 Require Import lin3e540_cross lin3e540_touch lin3e540_visit lin3e540_blocks.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e544_head lin3e546_gate lin3e544_restore lin3e548_max.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma rise_limit ka Q P z w :
 6<=ka -> P=upperP ka -> Rise P (atDate ka Q) z w ->
 rootShape ka Q z -> rootLimit ka Q.
Proof.
 intros K E V. remember (atDate ka Q) as r eqn:R.
 destruct V as [P r L M V|f r rs G b t H F|f r rs g t H F T|f r rs g gf t u H F T L A];subst r.
 - intros (rs & G & a & b & t & X & _). discriminate.
 - intro I. exact (any_budget _ _ _ _ _ _ _ _ K E H I).
 - intro I. exact (any_budget _ _ _ _ _ _ _ _ K E H I).
 - intro I. exact (any_budget _ _ _ _ _ _ _ _ K E H I).
Qed.
Lemma contact_limit ka Q P ds ss C x v :
 6<=ka -> P=upperP ka -> descend P ds ss (atDate ka Q) C x v ->
 rootShape ka Q (zoneT ds ss [loose C v]) -> rootLimit ka Q.
Proof.
 intros K E A. remember (atDate ka Q) as r eqn:R.
 destruct A as [w x v G B T|w ds ss r rs G g gf C x v s H A];subst.
 - cbn [zoneT]. rewrite E. intro J. exact (False_rect _ (root_lone _ _ _ J)).
 - intro I. exact (any_budget _ _ _ _ _ _ _ _ K E (proj1 (proj1 H)) I).
Qed.
Theorem necessary ka Q a p z b e w :
 6<=ka -> visit ka Q a p z b e w -> rootShape ka Q z -> rootLimit ka Q.
Proof.
 intros K V. destruct V as [db p z w A|f ds row ss p r a b j e D Stop Scale|
   ds ss C x v p r Scan Space].
 - exact (rise_limit _ _ _ _ _ K eq_refl A).
 - destruct row as [[[rs G] [g|]] [gf|]];try solve [destruct ds;contradiction].
   assert (H:charged f r rs G g gf) by (destruct ds;exact (proj1 Stop)).
   intro I. exact (any_budget _ _ _ _ _ _ _ _ K D (proj1 (proj1 H)) I).
 - exact (contact_limit _ _ _ _ _ _ _ _ K eq_refl Scan).
Qed.
Theorem scheduled_limit ka Q q a p z b e w :
 6<=ka -> rootShape ka Q z -> schedule ka Q (S q) a p z b e w ->
 rootLimit ka (Q+q).
Proof.
 intro K. revert Q a p z. induction q as [|q IH];intros Q a p z I (f & h & u & V & T).
 - rewrite Nat.add_0_r. exact (necessary _ _ _ _ _ _ _ _ K V I).
 - rewrite Nat.add_succ_r.
   exact (IH (S Q) f h u (visit_root _ _ _ _ _ _ _ _ K V I) T).
Qed.

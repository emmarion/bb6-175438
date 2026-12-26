From L3 Require lin3e20_zone lin3e281_clear lin3e299_loose lin3e41_tow lin3e525_tick lin3e539_unwind lin3e540_cross.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e281_clear.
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
Local Opaque lin3e190_merge.mass lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e258_forecast.forecast lin3e223_place.bigToken lin3e257_gate.outR.
From L3 Require Import lin3e525_tick.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast lin3e280_gap.coin.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e258_forecast.forecast.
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
From L3 Require Import lin3e539_unwind lin3e540_cross.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition digitR (v:lev) :=
 match v with
 | (_,None,None)=>0 | (_,Some _,None)=>1
 | (_,None,Some _)=>2 | (_,Some _,Some _)=>3
 end.
Fixpoint phaseSum (z:list lev) :=
 match z with []=>0 | v::t=>digitR v+4*phaseSum t end.
Lemma ordinary_sum P r z w :
 Rise P r z w -> phaseSum w=S (phaseSum z).
Proof.
 intro A. induction A.
 - reflexivity.
 - destruct b;reflexivity.
 - reflexivity.
 - change (0+4*phaseSum z'=S (3+4*phaseSum z)). lia.
Qed.
Lemma cleared_sum ds ss r y :
 phaseSum (zoneT ds (cleared ds ss r y) [])=0.
Proof.
 revert ss r. induction ds as [|d ds IH];intros [|s ss] r;try reflexivity.
 cbn [cleared zoneT phaseSum]. rewrite IH. reflexivity.
Qed.
Lemma refill_sum ds ss r y : phaseSum (refill ds ss r y)=0.
Proof.
 revert ss r. induction ds as [|d ds IH];intros [|s ss] r;try reflexivity.
 cbn [refill phaseSum]. rewrite IH. reflexivity.
Qed.
Definition rate P:=3*P+8.
Lemma rate_next P : rate (Pnx P)=rate P*4.
Proof. unfold rate,Pnx. lia. Qed.
Theorem fall_sum P ds ss r C x v :
 descend P ds ss r C x v ->
 rate P*S (phaseSum (zoneT ds ss [loose C v]))=2*rate C.
Proof.
 intro A. induction A.
 - change (rate (dP w)*2=2*rate (dP w)). lia.
 - rewrite rate_next in IHA.
   change (rate (dP w)*S (3+4*phaseSum (zoneT ds ss [loose C v]))=2*rate C).
   rewrite <-IHA. ring.
Qed.

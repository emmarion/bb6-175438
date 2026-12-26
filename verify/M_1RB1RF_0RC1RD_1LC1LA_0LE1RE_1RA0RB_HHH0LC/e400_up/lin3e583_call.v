From L3 Require lin3e257_gate lin3e577_action lin3e577_path lin3e582_flow lin3e582_route lin3e582_tick lin3e583_pass.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
From L3 Require Import lin3e577_action lin3e577_path.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e257_forget.atR lin3e257_forget.moveR lin3e504_hist.due lin3e505_pay.exitPay lin3e257_div.token lin3e525_tick.lastPaid.
From L3 Require Import lin3e582_route lin3e582_flow lin3e582_tick lin3e583_pass.
Local Open Scope nat_scope.
Lemma route_prior P f u q a p z b e w :
 wideActions P f u q a p z b e w -> routeActions P f u q a p z b e w.
Proof.
 revert u a p z. induction q as [|q IH];intros u a p z A;[exact A|].
 destruct A as (c & i & t & V & R).
 exists c,i,t. exact (conj (include_wide _ _ _ _ _ _ _ _ V) (IH _ _ _ _ R)).
Qed.
Lemma prior_pay d x g gf : enough d x g gf -> reserved d x g gf.
Proof.
 intro H. destruct (widen d x g gf H) as [B U]. exact (conj (old_route _ _ _ B) U).
Qed.

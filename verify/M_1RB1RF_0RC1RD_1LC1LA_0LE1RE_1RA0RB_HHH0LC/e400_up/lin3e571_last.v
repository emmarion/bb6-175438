From L3 Require lin3e20_zone lin3e564_receipt.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e20_zone.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e564_receipt.
Local Open Scope nat_scope.
Definition lastPrice p (z:list lev) :=
 exists t w,z=t++[w] /\ priceField p [w].
Lemma price_tail p z :
 lastPrice p z -> List.tl z<>[] -> lastPrice p (List.tl z).
Proof.
 intros ([|a t] & w & -> & B) H;[contradiction|].
 exists t,w. exact (conj eq_refl B).
Qed.
Lemma price_single p z :
 lastPrice p z -> List.tl z=[] -> priceField p z.
Proof.
 intros ([|a t] & w & -> & B) H;[exact B|].
 change (t++[w]=[]) in H. apply app_eq_nil in H. destruct H as [_ E]. discriminate.
Qed.

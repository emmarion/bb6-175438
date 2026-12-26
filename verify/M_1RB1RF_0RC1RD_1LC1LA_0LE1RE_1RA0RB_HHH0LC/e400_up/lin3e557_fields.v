From L3 Require lin3e223_place lin3e257_budget lin3e257_forget lin3e257_gate lin3e257_measured lin3e271_full lin3e288_reserve lin3e41_tow lin3e504_hist lin3e505_pay lin3e505_step lin3e507_seq lin3e525_tick lin3e534_land lin3e549_second lin3e551_gap lin3e556_head.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e271_full lin3e288_reserve lin3e525_tick lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_budget lin3e257_forget lin3e257_measured lin3e504_hist lin3e505_pay lin3e534_land lin3e223_place lin3e549_second lin3e505_step.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token exitPay outR.
From L3 Require Import lin3e551_gap.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent outR.
Local Open Scope Z_scope.
Local Opaque outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e504_hist.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e556_head lin3e507_seq.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition rootAge u := 2*S (S u).
Lemma three_updates ka q v : 6<=ka ->
 snd (atR (lowD ka 3) 3 (due ka q,v))=
 advance ka (S (S q)) (advance ka (S q) (advance ka q v)).
Proof.
 intro K. unfold advance.
 rewrite !due_step by exact K. reflexivity.
Qed.
Lemma three_slots f a b c d G :
 localNext f c (localNext f b (localNext f a (d,G,None,None))) =
 (S (S d),sixGap (dP f),Some (train_cost (dP f) (outR f b (S d)) (outR f c (S d))),
   Some (save (dP f) G (outR f a d) (outR f b (S d)))).
Proof. reflexivity. Qed.
Local Transparent exitPay.
Lemma request_fields ka u : 6<=ka ->
 let d:=rootAge u in let P:=upperP ka in let G:=Z.to_N (normalGap ka u) in
 expected ka u=(S (S d),sixGap P,Some (fee ka d),
   Some (save P G (exitPay ka (2*d) d) (exitPay ka (2*d+1) (S d)))).
Proof.
 intros K d P G. unfold expected,launch. rewrite three_updates by exact K.
 rewrite (proj1 (markers_four (S (S u)))).
 replace (4*S (S u)) with (2*d) by (unfold d,rootAge;lia).
 replace (S (S (2*d))) with (2*d+2) by lia. replace (S (2*d)) with (2*d+1) by lia.
 unfold advance. fold d. rewrite three_slots. unfold fee,train_cost,exitPay. reflexivity.
Qed.

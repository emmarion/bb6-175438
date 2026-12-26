From L3 Require lin3e257_budget lin3e257_div lin3e257_forget lin3e257_gate lin3e258_forecast lin3e261_pay lin3e271_full lin3e288_reserve lin3e39_link lin3e41_tow lin3e525_tick lin3e530_ledger lin3e549_fee lin3e549_four lin3e549_weight.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e530_ledger lin3e549_four lin3e41_tow lin3e257_div lin3e271_full lin3e288_reserve lin3e525_tick lin3e257_gate lin3e258_forecast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e549_fee lin3e257_budget lin3e549_weight lin3e257_forget lin3e261_pay.
Local Open Scope Z_scope.
Definition cycleInput d r q j G : input :=
 (inputAt (dlam d) (dkap d) r (S q),(S j,G,None,None)).
Definition cycleCore d := passAt (dlam d) (dkap d).
Definition paidGap d x := (Z.to_N (fromRow d x)-2)%N.
Definition given d z := payment d (fst z) (snd z).
Lemma fields_four d a b c e j G :
 let P:=dP d in
 let A:=outR d a (S j) in let B:=outR d b (S (S j)) in
 let C:=outR d c (S (S j)) in let X:=outR d e (S (S (S j))) in
 let F:=localNext d c (localNext d b (localNext d a (S j,G,None,None))) in
 let g:=train_cost P B C in let gf:=save P G A B in
 emit d (e,F)=further P X g gf /\
 payment d e F=token P X g /\
 localNext d e F=(S (S (S j)),(Z.to_N (token P X g)-2)%N,None,None).
Proof. repeat split;reflexivity. Qed.
Local Opaque outR token bill lin3e230_cost.thirdGap localNext train_cost save.
Theorem fields_cycle d r q j G :
 2<=dlam d -> (j<=q)%nat ->
 let z:=cycleInput d r q j G in let x:=cycleCore d r q j in
 emit d (atR d 3 z)=toRow d x G /\
 given d (atR d 3 z)=fromRow d x /\
 atR d 4 z=cycleInput d r (S (S (S (S q)))) (S (S j)) (paidGap d x) /\
 cycleCore d r (S (S (S (S q)))) (S (S j))=nextCore d x.
Proof.
 intros L J z x.
 set (a:=inputAt (dlam d) (dkap d) r).
 destruct (cycle_payments (dlam d) (dkap d) r L q j J) as (A & B & C & X & Y).
 pose proof (fields_four d (a (S q)) (a (S (S q))) (a (S (S (S q))))
    (a (S (S (S (S q))))) j G) as H. cbv zeta in H.
 change (outR d (a (S q)) (S j)=reG (dlam d) (dkap d) x) in A.
 change (outR d (a (S (S q))) (S (S j))=rbG (dlam d) (dkap d) x) in B.
 change (outR d (a (S (S (S q)))) (S (S j))=rcG (dlam d) (dkap d) x) in C.
 change (outR d (a (S (S (S (S q))))) (S (S (S j)))=rdG (dlam d) (dkap d) x) in X.
 rewrite A,B,C,X in H. destruct H as (E & T & U).
 split;[exact E|]. split;[exact T|]. split;[|exact Y].
 change ((a (S (S (S (S (S q))))),snd (atR d 4 z))=
    (a (S (S (S (S (S q))))),(S (S (S j)),paidGap d x,None,None))).
 f_equal. exact U.
Qed.

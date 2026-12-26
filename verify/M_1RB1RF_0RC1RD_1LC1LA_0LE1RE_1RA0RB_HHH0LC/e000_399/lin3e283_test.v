From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e257_budget lin3e258_forecast lin3e261_birth lin3e261_pay.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e263_scheme lin3e263_rule lin3e273_local lin3e283_age.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Fixpoint appendRow (ds:list ldat) (e:ldat) mode Q {struct ds} :=
 match ds with
 | []=>[e]
 | _::tail=>if fullAt Q then appendRow tail e (over mode) (age mode Q) else []
 end.
Fixpoint newFields ds e mode Q r top {struct ds} :=
 match ds with
 | []=>brief (seedRow e r)
 | d::tail=>
   let v:=valueAt d tail (source mode) Q r top in
   if fullAt Q then newFields tail e (over mode) (age mode Q) (forecast d r v) top
   else match tail with []=>localNext d r v | _::_=>top end
 end.
Fixpoint canPay ds e mode Q r top {struct ds} : Prop :=
 match ds with
 | []=>False
 | d::tail=>
   let v:=valueAt d tail (source mode) Q r top in
   payable d r v /\
   if fullAt Q then
     match tail with
     | []=>source (over mode)=created /\ age mode (Q+1)=1 /\ birthOK d e r v
     | _::_=>lost mode<=Q/4 /\
         canPay tail e (over mode) (age mode Q) (forecast d r v) top
     end
   else True
 end.
Lemma append_cases ds e z Q : appendRow ds e z Q=[] \/ appendRow ds e z Q=[e].
Proof.
 revert z Q. induction ds as [|d t IH];intros z Q;[right;reflexivity|].
 cbn [appendRow]. destruct (fullAt Q);[apply IH|left;reflexivity].
Qed.

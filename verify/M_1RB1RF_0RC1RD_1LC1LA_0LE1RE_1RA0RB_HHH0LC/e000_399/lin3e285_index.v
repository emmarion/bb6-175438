From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e258_forecast lin3e259_index.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e259_origin lin3e259_block lin3e283_age lin3e283_test lin3e284_flow lin3e273_local.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint history i ds e z Q (F:nat->Z) top {struct i} :=
 match i with
 | 0=>top
 | S j=>newFields ds e z (Q+j) (F j) (history j ds e z Q F top)
 end.
Definition payable_at q ds e z Q (F:nat->Z) top :=
 forall i,i<q -> canPay ds e z (Q+i) (F i) (history i ds e z Q F top).
Definition feed ka A Q i := currentR ka A (Q+i).
Local Opaque fields newFields canPay currentR.
Local Transparent fields.
Lemma root_history i ka ds e A z Q top :
 history i ds e z Q (feed ka A Q) top=fields i ka ds e A z Q top.
Proof.
 induction i as [|i IH];[reflexivity|].
 replace (S i) with (i+1) at 2 by lia. rewrite fields_add.
 cbn [history]. rewrite IH. reflexivity.
Qed.
Local Opaque fields.
Lemma root_charges q ka ds e A z Q top :
 payable_at q ds e z Q (feed ka A Q) top <-> charges q ka ds e A z Q top.
Proof.
 split;intros C i L;specialize (C i L).
 - rewrite root_history in C. unfold feed in C. exact C.
 - rewrite root_history. unfold feed. exact C.
Qed.
Definition ready_date z Q := Q mod 4=0 /\ lost z<=Q/4.
Lemma clock_position Q i j :
 Q mod 4=0 -> j<4 -> clockAt (Q+(4*i+j))=j.
Proof.
 intros E H. unfold clockAt. replace (Q+(4*i+j)) with ((Q+j)+i*4) by lia.
 rewrite Nat.mod_add by lia. rewrite Nat.add_mod by lia. rewrite E.
 rewrite Nat.add_0_l,Nat.mod_mod by lia. apply Nat.mod_small. exact H.
Qed.
Lemma upper_position z Q i :
 ready_date z Q -> age z (Q+(4*i+3))=age z Q+i.
Proof.
 intros [C L]. unfold age.
 pose proof (Nat.div_mod Q 4 ltac:(lia)).
 replace (Q+(4*i+3)) with (3+(Q/4+i)*4) by lia.
 rewrite Nat.div_add by lia. change (3/4) with 0. lia.
Qed.
Definition lower_fields d z Q r :=
 recover d (clockAt Q) (countAt (source z) Q) r.
Definition pass_up d z Q (F:nat->Z) i :=
 let t:=4*i+3 in forecast d (F t) (lower_fields d z (Q+t) (F t)).
Definition lower_cost q d z Q (F:nat->Z) :=
 forall i,i<q -> payable d (F i) (lower_fields d z (Q+i) (F i)).

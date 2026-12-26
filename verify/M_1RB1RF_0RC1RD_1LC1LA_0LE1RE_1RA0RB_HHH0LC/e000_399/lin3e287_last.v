From L3 Require lin3e257_forget lin3e257_jump lin3e259_index lin3e261_pay lin3e263_age lin3e263_rule lin3e263_scheme lin3e273_local lin3e283_age lin3e283_test lin3e285_index lin3e287_feed lin3e287_orbit lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e257_forget lin3e259_index lin3e261_pay.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e263_scheme lin3e263_rule lin3e283_age lin3e283_test lin3e273_local lin3e285_index lin3e257_jump lin3e287_orbit lin3e287_feed.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque atR lin3e257_gate.scaleR lin3e257_budget.localNext payable affineAt birthOK.
Lemma top_history d e z Q r F v i :
 LvD d -> clockAt Q=0 -> affine_feed 4 d r F -> i<4 ->
 history i [d] e z Q F v=snd (atR d i (r,v)).
Proof.
 intros D C A H. induction i as [|i IH];[reflexivity|].
 assert (L:fullAt (Q+i)=false).
 { unfold fullAt. rewrite quarter_date by exact C. rewrite Nat.mod_small by lia.
   apply Nat.eqb_neq. lia. }
 change (newFields [d] e z (Q+i) (F i) (history i [d] e z Q F v)=snd (atR d (S i) (r,v))).
 rewrite IH by lia. cbn [newFields valueAt]. rewrite L,A by lia.
 rewrite <-(balance_index d r v i (proj1 (proj2 D))). reflexivity.
Qed.
Lemma top_payment d e z Q r F v i :
 let x:=atR d i (r,v) in
 LvD d -> clockAt Q=0 -> affine_feed 4 d r F -> i<4 ->
 (canPay [d] e z (Q+i) (F i) (history i [d] e z Q F v) <->
 payable d (fst x) (snd x) /\
 (i=3 -> source (over z)=created /\ age z (Q+4)=1 /\ birthOK d e (fst x) (snd x))).
Proof.
 intros x D C A H. rewrite (top_history d e z Q r F v i D C A H),A by lia.
 rewrite <-(balance_index d r v i (proj1 (proj2 D))).
 cbn [canPay valueAt]. fold x. apply and_iff_compat_l.
 unfold fullAt. rewrite quarter_date by exact C. rewrite Nat.mod_small by exact H.
 destruct (Nat.eqb_spec i 3) as [->|N].
 - replace (Q+3+1) with (Q+4) by lia. tauto.
 - tauto.
Qed.

From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin.
Import ListNotations.
From L3 Require Import lin3e259_block lin3e221_loop lin3e228_loop lin3e264_layout lin3e283_test lin3e283_live lin3e283_turn lin3e283_request lin3e268_sizes lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint fields (q:nat) ka ds e A z Q top {struct q} :=
 match q with
 | 0=>top
 | S t=>fields t ka ds e A z (Q+1) (newFields ds e z Q (currentR ka A Q) top)
 end.
Definition charges q ka ds e A z Q top :=
 forall i,i<q -> canPay ds e z (Q+i) (currentR ka A (Q+i)) (fields i ka ds e A z Q top).
Lemma fields_add h q ka ds e A z Q top :
 fields (h+q) ka ds e A z Q top =
 fields q ka ds e A z (Q+h) (fields h ka ds e A z Q top).
Proof.
 revert Q top. induction h as [|h IH];intros Q top.
 - rewrite Nat.add_0_r. reflexivity.
 - cbn [Nat.add fields]. replace (Q+S h) with (Q+1+h) by lia. apply IH.
Qed.
Lemma charges_cut h q ka ds e A z Q top :
 charges (h+q) ka ds e A z Q top ->
 charges h ka ds e A z Q top /\
 charges q ka ds e A z (Q+h) (fields h ka ds e A z Q top).
Proof.
 intro P. split;intros i L.
 - apply P. lia.
 - specialize (P (h+i) ltac:(lia)). rewrite fields_add,Nat.add_assoc in P. exact P.
Qed.
Definition PaidSpan q :=
 forall n irr l Rt v x u y a j w A b m s Q top c look,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m s in
 2<=A -> 16*b<=Q -> m<=extraCount b Q -> Q+q<=due m b s+1 ->
 2<=look -> window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 2*pairsAt A (Q+q)<=N -> charges q ka ds (p m) A z Q top ->
 DatedInv n N l Rt ds A z Q top c ->
 exists dst, c -[tm]->+ dst /\
 DatedInv n N l Rt (shelf d f p (after_due m b s (Q+q))) A z (Q+q)
   (fields q ka ds (p m) A z Q top) dst.
Local Opaque cntA higher due canPay DatedInv.
Theorem one_span : PaidSpan 1.
Proof.
 intros n irr l Rt v x u y a j w A b m s Q top c look ka N d f p ds z B L M U _ W J C H.
 specialize (C 0 (le_n 1)). rewrite Nat.add_0_r in C.
 assert (K:after_due m b s (Q+1)<=extraCount b (Q+1)).
 { unfold after_due. destruct (Nat.ltb_spec (due m b s) (Q+1)).
   - replace Q with (due m b s) by lia. apply due_capacity.
   - exact (Nat.le_trans _ _ _ M (extra_mono b Q (Q+1) ltac:(lia))). }
 pose proof (shelf_ok n irr (Q+1) A b a j w v x u y _ K J) as D.
 pose proof (due_step d f p m A b s Q (currentR ka A Q) top L ltac:(lia) C) as E.
 cbv zeta in D,E. fold ka d f p in D. rewrite <-E in D |- *.
 exact (proj2 (dated_turn n N l Rt (ka+5) (ka+6) v (f::map p (seq 0 m))
    (p m) A z Q top c look B D W J C H)).
Qed.

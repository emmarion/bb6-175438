From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e255_tick lin3e257_gate lin3e257_forget.
Import ListNotations.
From L3 Require Import lin3e259_origin lin3e259_block lin3e228_free lin3e228_loop lin3e227_relay lin3e257_measured lin3e259_move.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque outR originG balanceAt.
Lemma phase_run ka w A Q h i :
 let d:=lowD ka w in let r:=currentR ka A Q in
 3<=ka -> 2<=A -> window ka (indexAt A Q) (waitingAt A Q) h -> i<=h ->
 forall v, priorR d i (currentR ka A (Q+i))=r /\
 fst (atR d i (r,v))=currentR ka A (Q+i).
Proof.
 intros d r K HA W. induction i as [|i IH];intros B v.
 - rewrite Nat.add_0_r. split;reflexivity.
 - destruct (IH ltac:(lia) v) as [P T].
   assert (E:currentR ka A (Q+S i)=scaleR d (currentR ka A (Q+i))).
   { pose proof (proj1 (window_checks _ _ _ _ K W i ltac:(lia))) as C.
     replace (indexAt A Q+8*i) with (indexAt A (Q+i)) in C by (unfold indexAt,pairsAt;lia).
     replace (waitingAt A Q+2*i) with (waitingAt A (Q+i)) in C by (unfold waitingAt;lia).
     unfold currentR.
     replace (indexAt A (Q+S i)) with (nextEight (indexAt A (Q+i))) by (unfold indexAt,pairsAt,nextEight;lia).
     replace (waitingAt A (Q+S i)) with (twoExtra (waitingAt A (Q+i))) by (unfold waitingAt,twoExtra;lia).
     exact (next_value _ _ _ K C). }
   rewrite E. split;[rewrite prior_scale by exact (root_ok ka _ _ _ K);exact P|].
   change (scaleR d (fst (atR d i (r,v)))=scaleR d (currentR ka A (Q+i))). rewrite T. reflexivity.
Qed.

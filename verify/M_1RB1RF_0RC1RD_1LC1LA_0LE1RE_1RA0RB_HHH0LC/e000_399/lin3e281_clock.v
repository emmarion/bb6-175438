From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e263_rule lin3e263_period.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition request_time h b k := firstTime h b + k*4^h.
Theorem requests d f ds e A b Q :
 let h:=length (d::f::ds) in
 16*b<=Q ->
 (extra (d::f::ds) e (established A 1 b) Q=[e] <->
   exists k,Q=request_time h b k).
Proof.
 intros h L. rewrite growth_period by exact L. fold h.
 assert (P:0<4^h) by (pose proof (Nat.pow_nonzero 4 h ltac:(lia));lia).
 unfold request_time,firstTime. split.
 - intros [[|k] H];[lia|]. exists k. rewrite Nat.mul_succ_l in H. lia.
 - intros [k E]. exists (S k). rewrite Nat.mul_succ_l. lia.
Qed.

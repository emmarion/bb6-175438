From L3 Require lin3e105_skel lin3e233_pass lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e727_six lin3e740_train lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e105_skel lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e727_six lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e233_pass lin3e740_train lin3e93_sweep.
Local Open Scope nat_scope.
Definition finishPay P := Z.to_nat (p4 P).
Theorem tail_end r P q p b s :
 (1<=r)%Z -> trainRoom P q p -> funding r false P q b s ->
 exists a,vobj s (lastObj p (finishPay P))=Some a /\
 margin r (p4 P) KV 1 (endSize q p) (rN (N.of_nat (finishPay P))) a.
Proof.
 intros Pos Room H. destruct (tail_train r P q p b s Pos Room H) as (u & T & F).
 destruct Room as (L & D & Q & U).
 assert (Y:q+p+5<=limit P).
 { unfold limit in *. rewrite Nat.pow_2_r in U|-*. nia. }
 pose proof (big_price P ltac:(lia)) as B.
 assert (E:Z.of_N (N.of_nat (finishPay P))=p4 P) by (unfold finishPay;lia).
 pose proof (small_cost P (q+p+2) ltac:(lia) ltac:(unfold limit in Y;lia)) as C.
 destruct (bank_end r (p4 P) KE 1 (q+p+2) u (N.of_nat (finishPay P)) KV 1 (3+(q+p+2))
   Pos C B ltac:(lia) ltac:(discriminate) F ltac:(lia) ltac:(lia) eq_refl)
    as (d & O & G).
 exists d. unfold endSize. replace (q+p+5) with (3+(q+p+2)) by lia.
 split;[cbn [lastObj vobj];rewrite T;exact O|exact G].
Qed.

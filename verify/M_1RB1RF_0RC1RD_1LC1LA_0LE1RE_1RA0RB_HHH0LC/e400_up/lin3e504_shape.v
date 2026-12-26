From L3 Require lin3e137_cnt lin3e221_loop lin3e221_next lin3e223_cycle lin3e224_class lin3e224_margin lin3e227_relay lin3e228_loop lin3e368_origin lin3e36_res lin3e502_date lin3e92_crossz.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e137_cnt lin3e221_loop lin3e223_cycle lin3e227_relay lin3e228_loop lin3e368_origin.
Import ListNotations.
From L3 Require Import lin3e502_date lin3e36_res lin3e224_class lin3e224_margin lin3e221_next lin3e92_crossz.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque balanceAt lin3e38_k2.c2K lin3e38_k2.kap2K.
Local Open Scope nat_scope.
Lemma date_gates n Q :
 let ka:=level n in 20<=ka -> 2*Q<=ka+2 -> first_date ka<=Q ->
 let i:=20+8*Q in let t:=3+2*Q in
 i0K ka+4<=firstIndex false (18+4*Q) /\ 2*(18+4*Q)<=cntA (S n) false /\
 relayIndex false (18+4*Q) i /\ gates ka i t /\ gates ka (nextEight i) (twoExtra t).
Proof.
 intros ka K H D i t. apply correct_date in D.
 assert (B:window ka i t 5).
 { pose proof (pK_big ka ltac:(lia)). unfold window,largeExp,margin,smallIndex,i,t. lia. }
 pose proof (window_checks ka i t 5 ltac:(lia) B) as C.
 split;[unfold firstIndex,lin3e368_origin.origin,i0K;pose proof (Nat.Div0.mul_div_le ka 2);lia|].
 split;[pose proof (kL_ge (S n));unfold cntA;unfold ka,level in *;destruct (Nat.even (S n));lia|].
 split;[unfold relayIndex,firstIndex,lin3e368_origin.origin,i;lia|].
 split.
 - pose proof (proj1 (C 0 ltac:(lia))) as A. rewrite !Nat.add_0_r in A. exact A.
 - replace (twoExtra t) with (t+2*1) by (unfold twoExtra;lia). exact (proj1 (C 1 ltac:(lia))).
Qed.

From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e241_size lin3e221_loop lin3e243_place lin3e243_affine lin3e243_range lin3e244_cap lin3e244_move lin3e244_loop lin3e244_five lin3e38_up lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma both_aligned n r h a :
 let ka:=level n in let z:=both3 ka r a in
 6<=h -> series3 ka r h -> (p4 (odd4 n)<=Z.of_nat a)%Z ->
 aligned3 ka (shift3 ka 4 r) z /\ length (rsOf z)=2.
Proof.
 intros ka z D F Y.
 set (b:=shift3 ka 1 r).
 pose proof (proj2 (initial_front n b a 0%N Y (F 1 ltac:(lia)))) as S0a.
 destruct (seed3 ka r h a ltac:(lia) F S0a) as (W & Len & Al).
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (two_shapes ka r 2 _ W) as (A & B & J & _ & V).
 destruct (next_zone ka r h 2 _ K F ltac:(lia) ltac:(rewrite Len;lia) Al A) as (T & _).
 destruct (next_zone ka r h 3 _ K F ltac:(lia) ltac:(rewrite J,Len;lia) T B) as (U & _).
 split;[exact U|rewrite Len in V;exact V].
Qed.

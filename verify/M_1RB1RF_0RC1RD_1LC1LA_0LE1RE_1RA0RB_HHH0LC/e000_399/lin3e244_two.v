From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e227_relay lin3e236_turns lin3e236_push lin3e224_class.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_cycle lin3e228_loop lin3e243_affine lin3e228_two lin3e229_window lin3e221_next lin3e224_margin lin3e244_move lin3e244_loop.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition eight f x := fourth f (fourth f x).
Lemma zone_window ka i t j :
 window ka i t (4+j) -> 2<=j ->
 window ka (fourth nextEight i) (fourth twoExtra t) j.
Proof.
 unfold window,fourth,thrice,twice,nextEight,twoExtra,largeExp,margin,smallIndex. lia.
Qed.
Theorem stack3_two n N k i t m l Rt r h u st c j w :
 let ka:=level n in let st':=twoZones ka r u st in
 lifts ka w -> 2*eight fourMore k<=N -> window ka i t (7+j) ->
 2<=j -> 4+m<=17*j ->
 2+u<=h -> S (length (rsOf st)+u)<=h -> waiting st ->
 Stack3 n N k i t m l Rt r h u st c ->
 full3 st' /\ length (rsOf st')=S (length (rsOf st)) /\
 exists dst, c -[tm]->+ dst /\
 Stack3 n N (eight fourMore k) (eight nextEight i) (eight twoExtra t)
   (4+m) l Rt r h (2+u) st' dst.
Proof.
 intros ka st' W J V A L D B H U.
 destruct (two_shapes ka r u st H) as (S1 & S2 & Len & F & T).
 split;[exact F|]. split;[exact T|].
 pose proof (zone_window ka i t (3+j) V ltac:(lia)) as V2.
 destruct (stack3_step n N k i t m l Rt r h u st c (4+j) w W
    ltac:(unfold eight,fourth,thrice,twice,fourMore in *;lia) V
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) S1 U)
    as (mid & P & R).
 destruct (stack3_step n N (fourth fourMore k) (fourth nextEight i) (fourth twoExtra t) (S (S m)) l Rt r h (S u)
    (advance3 ka (shift3 ka u r) st) mid j w W J V2 A L D
    ltac:(rewrite Len;lia) S2 R) as (dst & Q & M).
 exists dst. exact (conj (progress_trans _ _ _ _ P Q) M).
Qed.

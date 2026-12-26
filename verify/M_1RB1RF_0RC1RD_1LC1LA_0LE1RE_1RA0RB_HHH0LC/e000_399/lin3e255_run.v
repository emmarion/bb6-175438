From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e228_loop lin3e227_relay.
Import ListNotations.
From L3 Require Import lin3e255_clock lin3e255_tick lin3e224_class lin3e221_next lin3e224_margin.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint path (q:nat) ds ka i t ss : option (list lst) :=
 match q with
 | 0=>Some ss
 | S p=>match upT closedTop ds 0%Z (balanceAt ka i t) ss [] with
   | Some (0%N,ss',[])=>path p ds ka (nextEight i) (twoExtra t) ss'
   | _=>None end
 end.
Lemma path_one ds ka i t ss ss' :
 path 1 ds ka i t ss=Some ss' <-> tick ds (balanceAt ka i t) ss ss'.
Proof.
 unfold tick. cbn [path].
 destruct (upT _ _ _ _ _ _) as [[[[|p] u] [|x z]]|];split;intro H;
   try discriminate;inversion H;reflexivity.
Qed.
Lemma path_split p q ds ka i t ss ss' :
 path (p+q) ds ka i t ss=Some ss' <->
 exists mid, path p ds ka i t ss=Some mid /\
 path q ds ka (i+8*p) (t+2*p) mid=Some ss'.
Proof.
 revert i t ss. induction p as [|p IH];intros i t ss.
 - rewrite !Nat.mul_0_r,!Nat.add_0_r. cbn [path].
   split;[intro E;exists ss;auto|intros (mid & E & H);inversion E;assumption].
 - change (S p+q) with (S (p+q)). cbn [path].
   destruct (upT _ _ _ _ _ _) as [[[[|b] u] [|x z]]|];
     try (split;[discriminate|intros (? & E & _);discriminate]).
   replace (i+8*S p) with (nextEight i+8*p) by (unfold nextEight;lia).
   replace (t+2*S p) with (twoExtra t+2*p) by (unfold twoExtra;lia).
   apply IH.
Qed.
Lemma window_tail ka i t j q :
 window ka i t (q+j) -> 2<=j -> window ka (i+8*q) (t+2*q) j.
Proof. unfold window,largeExp,margin,smallIndex. lia. Qed.
Lemma window_shrink ka i t j p :
 window ka i t j -> 2<=p -> p<=j -> window ka i t p.
Proof. unfold window,largeExp,margin,smallIndex. lia. Qed.

From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_fresh lin3e228_free lin3e227_relay lin3e228_two.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e255_run lin3e236_turns lin3e255_free.
Local Open Scope nat_scope.
Lemma path_cons q ds ka i t ss mid out :
 tick ds (balanceAt ka i t) ss mid ->
 path q ds ka (nextEight i) (twoExtra t) mid=Some out ->
 path (S q) ds ka i t ss=Some out.
Proof. unfold tick. intros A B. cbn [path]. rewrite A. exact B. Qed.
Lemma prepare32 ka i t a b e tail rs y rest out :
 let ds:=root ka a b e::tail in
 ready4 ka i t rs y ->
 tick ds (balanceAt ka (thrice nextEight i) (thrice twoExtra t))
   (triple ka i t rs y::rest) out ->
 path 4 ds ka i t (freshL rs y::rest)=Some out.
Proof.
 intros ds ((_ & F) & (_ & G) & (_ & H) & _) C.
 refine (path_cons _ _ _ _ _ _ _ _ (free_tick ka i t (freshL rs y) a b e tail rest I F) _).
 refine (path_cons _ _ _ _ _ _ _ _ (free_tick ka (nextEight i) (twoExtra t) (advance ka i t (freshL rs y)) a b e tail rest I G) _).
 refine (path_cons _ _ _ _ _ _ _ _ (free_tick ka (twice nextEight i) (twice twoExtra t) (twoTurns ka i t (freshL rs y)) a b e tail rest I H) _).
 apply path_one. exact C.
Qed.

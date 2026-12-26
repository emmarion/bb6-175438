From L3 Require lin3e227_relay lin3e228_free lin3e228_two lin3e236_fresh lin3e236_turns lin3e255_free lin3e255_prepare lin3e255_run lin3e256_join lin3e41_fin.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_fresh lin3e41_fin lin3e228_free lin3e227_relay lin3e228_two.
Import ListNotations.
From L3 Require Import lin3e236_turns lin3e256_join lin3e255_prepare lin3e255_run lin3e255_free.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e255_tick.tick path lin3e41_tow.upT advance balanceAt.
Lemma lower_three ka i t w rs y st :
 ready4 ka i t rs y ->
 path 3 (specs ka w) ka i t [freshL rs y;st]=Some [triple ka i t rs y;st].
Proof.
 intros ((_ & F) & (_ & G) & (_ & H) & _).
 change 3 with (S (S 1)).
 refine (path_cons _ _ _ _ _ _ _ _ (free_tick ka i t (freshL rs y) (ka+5) (ka+6) w [d3K ka 0 0 0] [st] I F) _).
 refine (path_cons _ _ _ _ _ _ _ _ (free_tick ka (nextEight i) (twoExtra t) (advance ka i t (freshL rs y)) (ka+5) (ka+6) w [d3K ka 0 0 0] [st] I G) _).
 apply path_one. exact (free_tick ka (twice nextEight i) (twice twoExtra t)
   (twoTurns ka i t (freshL rs y)) (ka+5) (ka+6) w [d3K ka 0 0 0] [st] I H).
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e228_loop.Loop lin3e221_start.count5 freshL triple.

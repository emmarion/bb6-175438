From BusyCoq Require BB62.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_inv lin3e38_fin lin3e228_free lin3e228_loop lin3e227_relay.
Import ListNotations.
From L3 Require Import lin3e38_k2 lin3e255_tick lin3e228_capacity lin3e229_facts lin3e38_up.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma free_tick ka i t st a b e tail rest :
 hasSpace st -> fits ka (balanceAt ka i t) st ->
 tick (root ka a b e::tail) (balanceAt ka i t) (st::rest) (advance ka i t st::rest).
Proof.
 destruct st as [[[rs G] [g|]] [f|]];intros H F;[contradiction|..].
 all: change (capSb lam2 (kap2K ka) (M2K ka) (balanceAt ka i t) rs=true) in F;
   unfold tick;cbn [upT];unfold upSd,upSP,upSF;
   cbn [root d2T dlam dkap dM];rewrite F;reflexivity.
Qed.
Lemma free_ready ka i t st j :
 3<=ka -> window ka i t j -> hasSpace st -> Aligned ka i t st ->
 length (rsOf st)<=17*j ->
 fits ka (balanceAt ka i t) st /\ Aligned ka (nextEight i) (twoExtra t) (advance ka i t st).
Proof.
 intros K W U A L. pose proof (window_checks _ _ _ _ K W) as H.
 split;[exact (capacity_guard _ _ _ _ _ K L H)|].
 refine (proj1 (upper_free ka i t st j K A U L H _)).
 unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia.
 exact (H 1 ltac:(destruct W as (_ & X & _);lia)).
Qed.

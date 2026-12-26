From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e222_guard lin3e222_child lin3e222_values lin3e213_pair lin3e233_middle lin3e233_word lin3e232_odd lin3e230_enter lin3e223_place lin3e365_middle lin3d31_orbit.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e190_merge lin3e194_cut lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition oddStop q s n G l r src :=
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in
 let j:=stopAt F U in let h:=remGap F U in let B:=mass F s (N.to_nat n) (N.to_nat G) in
 let I:=atOdd q s G in
 oddHit q j h (shortOdd q s G) /\ lin3e233_middle.middle q I /\
 exists W, Rep (firstOdd q I) W (N.of_nat h) /\
 src -[tm]->* cfgS (firstOdd q I) W l (B-(cellsFN F j+h)) ([S0]^^h *> r).
Theorem next_stop ka i j w s n g l Xs r : 3<=ka ->
 childNumbers ka i j w s n ->
 (0<childTest ka i j w /\ 4*childTest ka i j w<=p4 (sizeM ka))%Z ->
 let G:=N.of_nat (afterChild ka g) in
 (Z.of_N G<=p4 (sizeM ka)*p4 (sizeM ka))%Z ->
 oddStop (above ka) s n G (ls l (btoks Xs)) r (ascent ka l Xs s n g r).
Proof.
 intros H T (A & B) G D.
 destruct (child_middle ka i j w s n G H T A B D) as (L & M).
 destruct T as (S1 & _). unfold oddStop,ascent.
 rewrite upperSize in S1,L,M |- *.
 destruct (stop_odd (upperP ka) s n G S1 L) as (Hit & Path).
 split;[exact Hit|]. split;[exact M|].
 destruct (odd_word (S (upperP ka)) _ _ s G ltac:(unfold upperP,Pnx;lia) Hit M) as (W & Q & Eq).
 exists W. split;[exact Q|].
 rewrite <-Eq. specialize (Path (ls l (btoks Xs)) r).
 unfold upAt in Path. rewrite lin3d31_orbit.phiO_N in Path.
 unfold G in *. rewrite !Nat2N.id in Path |- *. exact Path.
Qed.

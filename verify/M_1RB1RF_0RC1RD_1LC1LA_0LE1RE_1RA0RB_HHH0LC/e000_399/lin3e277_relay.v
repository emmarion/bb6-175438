From BusyCoq Require TM.
From L3 Require lin3d31_orbit lin3e20_zone lin3e221_loop lin3e222_child lin3e223_eight lin3e223_place lin3e224_rear lin3e227_relay lin3e230_enter lin3e230_loop lin3e277_rows lin3e41_tow lin3e9_unit lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e230_enter.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e277_rows lin3e230_loop lin3e221_loop lin3e223_eight lin3e222_child lin3e223_place lin3e224_rear lin3e227_relay.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition tower_stop ka N k i t l Rt ds ss dst :=
 exists u x, carryData ka (nextEight i) (twoExtra t) u x /\
 stopped_rows ds ss (balanceAt ka i t) u x (relayLeft ka N k i t l) Rt dst.
Local Opaque stopped_rows lin3e9_inv.btoks lin3e230_cost.thirdGap.
Theorem relay_stop n N k i t l Rt d ds row rows c :
 let ka:=level n in
 dP d=upperP ka ->
 run_rows d ds row rows (balanceAt ka i t) ->
 Relay n N k i t l (denZ (upperP ka) (zoneT (d::ds) (row::rows) []) Rt) c ->
 exists dst, c -[tm]->+ dst /\ tower_stop ka N k i t l Rt (d::ds) (row::rows) dst.
Proof.
 intros ka Size Run (_ & _ & _ & G & A & s & m & u & x & B & C & ->).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (relay_guard _ _ _ _ _ _ _ K G A B C) as D.
 pose proof (proj1 C) as T. rewrite upperSize in D,T.
 set (gap:=newGap ka (nextEight i) (twoExtra t) s m).
 set (R:=N.of_nat (afterChild ka gap)).
 assert (E:(Z.of_N R-Z.of_N (bOf (S (upperP ka)) u)=balanceAt ka i t)%Z).
 { unfold R,gap. fold ka in D. lia. }
 unfold run_rows in Run. rewrite Size in Run.
 destruct (Run u x R T E (relayLeft ka N k i t l) Rt) as (dst & Path & Z0).
 unfold upAt in Path. unfold R in Path. rewrite Nat2N.id in Path.
 unfold ascent. rewrite upperSize. rewrite lin3d31_orbit.phiO_N in Path.
 exists dst. split;[exact Path|]. exists u,x. exact (conj C Z0).
Qed.

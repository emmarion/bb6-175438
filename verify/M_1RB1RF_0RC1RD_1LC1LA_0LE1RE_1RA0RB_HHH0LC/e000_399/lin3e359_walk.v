From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3d25_train lin3d27_death lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e17_val lin3c3_marker lin3e51_sweepv lin3e116_abs lin3e197_dash lin3e12_place lin3e209_supply lin3e359_turn lin3e359_train lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition returnV p J := afterDd (end_size p) (trv (2*p) (tailV p J)).
Definition fee p := tlenN (dtsN (2*p))+15.
Theorem finish_regular p J W G : 10<=p -> windowV p J ->
 Rep (K1,[],tsize p,tailV p J) W G ->
 let q:=next_size p in let V:=returnV p J in let b:=finishPay p in
 (12*Z.of_nat q<=V-Z.of_nat b /\ V<=p4 (S q))%Z /\
 forall l j r, exists X N n, Rep (KE,[0],q,(V-Z.of_nat b)%Z) X N /\
 n+cl KE [0] X+N.to_nat N=j+cl K1 [] W+N.to_nat G+(fee p+b) /\
 cfgK K1 [] W l j ([S0]^^(N.to_nat G) *> trainR (dtr (wide p-1))
   (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^b *> r)) -[tm]->*
 cfgK KE [0] X l n ([S0]^^(N.to_nat N) *> r).
Proof.
 intros H A R q V b.
 destruct (regular_train p J H A) as (T & B & F).
 destruct (regular_end _ _ H B F) as (E & L & U).
 split;[exact (conj L U)|].
 assert (C:vobj (K1,[],tsize p,tailV p J) (OA (dtsN (2*p)) (N.of_nat b)) =
   Some (KE,[0],q,(V-Z.of_nat b)%Z)).
 { cbn [vobj]. rewrite T. exact E. }
 intros l j r.
 destruct (vobjXC_ok _ (OA (dtsN (2*p)) (N.of_nat b)) _ C W G R l j r)
  as (X & N & n & M & Run & Cost).
 exists X,N,n. split;[exact M|]. split.
 - cbn [clS olen1] in Cost. rewrite Nat2N.id in Cost. unfold fee. lia.
 - cbn [objsV] in Run. rewrite Nat2N.id in Run.
   replace (wide p-1) with (2*p) by (unfold wide;lia).
   rewrite dts_train by lia. exact Run.
Qed.

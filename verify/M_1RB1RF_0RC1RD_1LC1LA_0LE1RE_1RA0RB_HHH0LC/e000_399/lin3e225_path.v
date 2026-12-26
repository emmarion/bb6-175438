From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e17_law.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e51_wake.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3d25_train lin3e17_any.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e38_lvk lin3e213_train lin3e20_zone lin3e203_parent lin3e218_return lin3e221_loop lin3e223_place lin3e224_guard lin3e224_cross lin3e224_merge lin3e225_short lin3e225_contact lin3e225_packet lin3e225_born lin3d31_death lin3d0_closure lin3e225_resume lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition childP n := S (depth n).
Lemma funded n g : (196*p4 (depth n)<=Z.of_nat g)%Z ->
 4<=g /\ (10*Z.of_N (LpN (childP n))<=Z.of_nat g)%Z.
Proof.
 intro Y. pose proof (four_pos (depth n)).
 pose proof (lin3e17_law.LpN_Z (childP n)) as D.
 unfold childP in D |- *. rewrite <-p4_eq,!fourS in D. lia.
Qed.
Definition highReturn p l m W h r :=
 cfgR l m (enc (2::dg W)) ([S0]^^(6*Lp p) *> trainR (dts p) (DdE *> [S0]^^h *> r)).
Theorem high_return n d y rho m l Xs X g r :
 let ka:=level n in let q:=qHigh ka in let p:=childP n in
 let D:=upperDebt ka d y in let B:=upperMass ka d y in let L:=highLeft l Xs X in
 upperOK ka d -> highPaid ka d rho m ->
 (p4 (depth n)<=3*Z.of_nat y /\ Z.of_nat y<=120*p4 (depth n))%Z ->
 (196*p4 (depth n)<=Z.of_nat g)%Z ->
 ready q D B /\ (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\
 exists A t c W h,
 collisionData q D B p A t c /\ length W=S q /\
 (Ew W=4*value q D+4)%Z /\ Z.of_nat h=(Z.of_nat g-chargeChild p c)%Z /\
 highState ka l Xs X y (obstruction p g r) rho m -[tm]->+ childAt p A t (g-c) L r /\
 childAt p A t (g-c) L r -[tm]->+ highReturn p L (3+t) W h r.
Proof.
 intros ka q p D B L U O (Y & T) G.
 pose proof (gap_for_stop n y Y) as A0. fold ka q in A0.
 destruct (high_contact n d y rho m l Xs X (obstruction p g r) U O ltac:(lia) T) as (R & E & _).
 split;[exact E|]. split;[exact R|]. fold ka q D in R.
 assert (Q:5<=q) by (unfold q,qHigh,upperP,Pnx;lia).
 assert (P:2<=p) by (unfold p,childP,depth,sizeV;lia).
 pose proof (lin3e38_lvk.p4_lin _ Q) as Z0. rewrite <-p4_eq in Z0.
 pose proof (base_range q) as Z1.
 assert (V:(12*Z.of_nat q<=value q D)%Z) by (unfold value;clear - R Z0 Z1;lia).
 destruct (high_values ka d y rho m O ltac:(lia)) as (J & K & M).
 destruct (birth_free q D B p rho (N.to_nat m) (y-4)
    ltac:(lia) ltac:(lia) ltac:(lia) V J K M) as (A & t & c & C & Path).
 destruct (funded n g G) as (G0 & F).
 destruct (unequal_return q D B p A t c g P ltac:(lia) C F) as (W & h & W0 & W1 & W2 & Ret).
 exists A,t,c,W,h.
 exact (conj C (conj W0 (conj W1 (conj W2 (conj (Path L g r G0) (Ret L r)))))).
Qed.

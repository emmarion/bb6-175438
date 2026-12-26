From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3w_wipe lin3e35_kap lin3e96_ind lin3e137_cnt lin3e196_short lin3e196_born lin3e17_val lin3c3_marker lin3e204_room lin3e205_pair lin3e209_drop lin3e72_ind lin3e91_irr lin3e112_cls lin3e112_join lin3e201_law lin3e201_apply lin3e202_path lin3e203_ret lin3e203_parent lin3e209_supply lin3e328_opening lin3e360_open lin3h01_single lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma irr_residual m Fb :
 lin3e205_pair.residual m true (Lres m Fb)=from_index m Fb 5.
Proof.
 unfold lin3e205_pair.residual,from_index.
 replace (cntA m false-5) with (cntA m true-4) by (rewrite (irr_less m);lia).
 reflexivity.
Qed.
Definition irrRear n g V r :=
 end_train (sizeV (t0 n)) (remains (sizeV (t0 n)) V (g-needed (t0 n))) r.
Definition irrBack n g x y V u c r :=
 let ka:=S (S n)+2 in
 end_train (tsize (P0K ka)) (lin3e209_drop.afterV ka 1 x y u c) (mk6 *> irrRear n g V r).
Definition irr_started n Fb g r src :=
 let ka:=S (S n)+2 in let p:=P0K ka in
 exists x y V u c v,
 (4*power (tsize p)<=Z.of_nat y<=3*p4 (S (sizeV (t0 n))))%Z /\
 (0<=backI (PbK ka) (atV ka 1) x)%Z /\
 (0<=V<=p4 (S (sizeV (t0 n))))%Z /\
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z /\
 birth_cost p c /\ c<=4 /\
 (p4 (S (tsize p))<=Z.of_nat v<=3*p4 (S (tsize p)))%Z /\
 src -[tm]->+ lin3w_wipe.CHr (from_index (S n) Fb 5) [2;v] [Tp] (irrBack n g x y V u c r).
Theorem irr_start n u Fb gd g r src : Nat.even n=false ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n u)) (dtsN (S (qE n))) ->
 needed (t0 n)<=g -> roomV (t0 n) g ->
 src -[tm]->+ DthAt (S n) Fb true gd (at_B n g r) ->
 irr_started n Fb g r src.
Proof.
 intros E D F G B.
 destruct (opening_at n u Fb gd g r src E D F G B)
   as (x & y & V & Y & X & W & u0 & c & v & U & C & C4 & Vb & Run).
 exists x,y,V,u0,c. exists v. rewrite irr_residual in Run.
 exact (conj Y (conj X (conj W (conj U (conj C (conj C4 (conj Vb Run))))))).
Qed.

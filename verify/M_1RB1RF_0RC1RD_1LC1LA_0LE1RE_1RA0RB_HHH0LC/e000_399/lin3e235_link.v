From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e36_res lin3e20_zone lin3e20_asc lin3e221_place lin3e221_loop lin3e223_place lin3e223_cycle lin3e38_fin lin3e224_rear lin3e34_tr lin3e227_relay lin3e227_upper lin3e228_capacity lin3e38_up lin3e228_free lin3e228_loop lin3e229_facts lin3e230_cross lin3e235_gaps lin3e230_loop lin3e235_walk lin3e235_refresh.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition resumed n N k i t l Rt st a c :=
 let ka:=level n in let st':=refresh ka (balanceAt ka i t) (rsOf st) a in
 length (rsOf st')=length (rsOf st) /\ hasSpace st' /\
 exists mid dst w,
 PairInv n N (S k) (S (twoExtra (twoExtra t))) (Placed w) l
   (denZ (upperP ka) (zone ka st') Rt) mid /\
 c -[tm]->+ mid /\ mid -[tm]->+ dst /\
 Loop n N (fourMore k) (nextEight i) (twoExtra t) l Rt st' dst.
Theorem return_loop n N k i t l st u x Bs a Rt j :
 let ka:=level n in let d:=balanceAt ka i t in
 i0K ka+3<=2*k -> i+16=2*k+1 -> 2*fourMore k<=N ->
 window ka i t j -> Aligned ka i t st -> fits ka d st ->
 carryData ka (nextEight i) (twoExtra t) u x ->
 labelsU ka d (rsOf st) u x Bs -> ge2 Bs -> (2<=a)%N ->
 (B0of (upperP ka) (M2K ka)<=Z.of_N (a-2))%Z ->
 resumed n N k i t l Rt st a (Walk (relayLeft ka N k i t l) Bs a Rt).
Proof.
 intros ka d I E J W A F C L B S0a Y.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window_checks _ _ _ _ K W) as H.
 pose proof (window_fits _ _ _ _ _ I E W) as U.
 assert (G:gates ka i t).
 { pose proof (H 0 (Nat.le_0_l _)) as V. rewrite !Nat.add_0_r in V. exact (proj1 V). }
 assert (T:checkAt ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia.
   exact (H 1 ltac:(destruct W as (_ & X & _);lia)). }
 assert (M:gates ka (nextEight (nextEight i)) (twoExtra (twoExtra t))).
 { replace (nextEight (nextEight i)) with (i+8*2) by (unfold nextEight;lia).
   replace (twoExtra (twoExtra t)) with (t+2*2) by (unfold twoExtra;lia).
   exact (proj1 (H 2 (proj1 (proj2 W)))). }
 destruct (refresh_ok ka i t st a K G T A F Y) as (O & P & V).
 destruct (return_relay n N k i t _ l (rsOf st) u x Bs a Rt I E J U (le_n _)
    (proj1 T) M C L B S0a) as (mid & dst & w & Inv & S1 & S2 & R).
 split;[exact P|]. split;[exact V|]. exists mid,dst,w.
 exact (conj Inv (conj S1 (conj S2 (conj O R)))).
Qed.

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
From L3 Require Import lin3e20_zone lin3e36_resK lin3e221_place lin3e221_loop lin3e223_place lin3e223_cycle lin3e224_guard lin3e224_class lin3e226_space lin3e227_room lin3e227_relay lin3e227_upper lin3e227_start lin3e224_margin lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition placedL ka i t y := afterL ka (balanceAt ka i t) (N.of_nat (y-2)).
Theorem first_relay n N k i t nn l y Rt c :
 let ka:=level n in let j:=nextEight i in let d:=twoExtra t in
 let h:=nextEight j in let f:=twoExtra d in let st:=placedL ka i t y in
 2*fourMore k<=N -> fitsK ka nn -> basePair ka k+10<=nn ->
 gates ka h f -> margin ka i t -> largeExp ka i t ->
 (p4 (exitSize n)<=Z.of_nat y)%Z ->
 Relay n N k i t l (denZ (upperP ka) (zStart ka y) Rt) c ->
 UpInv ka st /\ exists mid dst w,
 PairInv n N (S k) (S f) (Placed w) l (denZ (upperP ka) (zone ka st) Rt) mid /\
 c -[tm]->+ mid /\ mid -[tm]->+ dst /\
 Relay n N (fourMore k) j d l (denZ (upperP ka) (zone ka st) Rt) dst.
Proof.
 intros ka j d h f st J F Y G M E V I.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (proj1 (proj2 (proj2 (proj2 I)))) as A.
 destruct (initial_upper ka _ _ K (upper_guard _ _ _ K A M E) (stack_room n y V)) as (U & Path).
 split;[exact U|].
 exact (relay_step n N k i t nn l (zStart ka y) (zone ka st) Rt c J F Y G
   (fun s m _=>Path (bigToken s m)) I).
Qed.

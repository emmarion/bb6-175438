From BusyCoq Require TM.
From L3 Require lin3e36_res.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e236_fresh.
Import ListNotations.
From L3 Require Import lin3e241_size lin3e221_loop lin3e223_cycle lin3e228_loop lin3e243_affine lin3e229_window lin3e244_loop lin3e245_window lin3e251_loaded lin3e251_loop lin3e253_space lin3e253_transfer lin3e253_offer lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition Linked4 n N k i t m l Rt r h u rs y v st c :=
 let ka:=level n in
 rs<>[] /\ (p4 (odd4 n)<=Z.of_nat y)%Z /\ syncedAt ka rs y v /\ pre4 ka st /\
 Stack3 n N k i t m l (tail4 ka st Rt) r h u (freshL rs y) c.
Theorem linked_step4 n N k i t m l Rt r h u rs y v st c j w w' st' :
 let ka:=level n in let z:=fill3 ka r u rs y in let d:=shift3 ka (3+u) r in
 let xs:=rebuilt3 ka d z in
 lin3e36_res.i0K ka+3<=2*k -> i+16=2*k+1 ->
 lifts ka w -> lifts3 ka w' -> 2*sixteen fourMore k<=N ->
 window ka i t (15+j) -> 2<=j -> 8+m<=17*j ->
 5+length rs+u<=h -> acts4 ka v st st' -> pre4 ka st' ->
 Linked4 n N k i t m l Rt r h u rs y v st c ->
 length xs=2+length rs /\
 exists a dst, c -[tm]->+ dst /\
 Linked4 n N (sixteen fourMore k) (sixteen nextEight i) (sixteen twoExtra t)
  (8+m) l Rt r h (4+u) xs a (update4 ka v) st' dst.
Proof.
 intros ka z d xs E Q W W' J V A L D Act Pre (R & Y & Sync & _ & H).
 pose proof (offer_advance ka r h u rs y v st st' Rt ltac:(unfold ka,level;lia)
    R (proj1 H) D (proj1 (proj2 H)) Sync Act) as O.
 destruct (block128 n N k i t m l _ r h u rs y c j w w' _
    E Q W W' J V A L D Y O H)
    as (Len & R' & b & dst & (-> & S0) & _ & B & Run & Next).
 fold ka z d xs in Len. split;[exact Len|].
 exists (N.to_nat b). exists dst. split;[exact Run|].
 split;[intro P;rewrite P in Len;discriminate|].
 exact (conj B (conj S0 (conj Pre Next))).
Qed.

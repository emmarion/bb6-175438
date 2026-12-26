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
From L3 Require Import lin3e36_res lin3e36_resK lin3e115_entry lin3e218_return lin3e222_guard lin3e222_child lin3e221_blocks lin3e221_place lin3e221_loop lin3e222_values lin3e223_place lin3e223_token lin3e223_lower lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition upperRemainder ka s g :=
 gapUpper (upperP ka) s (afterChild ka g).
Definition upperReturn ka i t s m := lowerGap ka i t (bigToken s m).
Theorem carry_return n N k nn t w s m g l r :
 let ka:=level n in let b:=basePair ka k in
 let i:=i6K ka b in let a:=i4K ka b in
 i0K ka+1<=2*k -> 2*S k<=N -> fitsK ka nn -> b+4<=nn ->
 token_floor ka a t -> enables ka i t ->
 childOK ka a (2+t) w -> childNumbers ka a (2+t) w s m ->
 (p4 (depth n)<=2*Z.of_nat (afterChild ka g))%Z ->
 let y:=upperRemainder ka s g in let W:=upperReturn ka i t s m in
 (p4 (depth n)<=3*Z.of_nat y)%Z /\
 (2*p4 (upperP ka)<=Z.of_nat W)%Z /\
 exists c, ascent ka (pending ka N k l) (blocks ka a t) s m g r -[tm]->+ c /\
 PairInv n N (S k) (S t) (Placed W) l (nextRear ka y r) c.
Proof.
 intros ka b i a I J F D T E C H R y W.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (place_upper ka (pending ka N k l) (blocks ka a t) s m g r (depth n)
    K (proj1 H) (deep_upper n) R) as (B & _ & P).
 destruct (upper_token _ _ _ _ _ _ K C H) as (X & _).
 destruct (lower_placement ka nn b t _ y (pending ka N (S k) l) r
    K F D T E X) as (V & c & Q & U).
 split;[exact B|]. split;[exact V|]. exists c.
 rewrite (split_pending ka N k l I J) in P |- *.
 split;[exact (progress_trans _ _ _ _ P Q)|].
 unfold PairInv. cbv zeta. fold ka. rewrite (proj1 (base_next _ _ I)).
 split;[lia|exact (conj J U)].
Qed.

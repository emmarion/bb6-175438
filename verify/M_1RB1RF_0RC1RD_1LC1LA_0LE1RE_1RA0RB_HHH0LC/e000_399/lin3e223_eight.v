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
From L3 Require Import lin3e36_res lin3e20_zone lin3e36_resK lin3e213_pair lin3e115_entry lin3e218_return lin3e220_choice lin3e222_guard lin3e222_child lin3e221_blocks lin3e221_loop lin3e222_values lin3e222_pair lin3e223_place lin3e223_token lin3e223_lower lin3e223_return lin3e223_cycle lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition newGap ka i t s m := cycleRear ka i t (upperReturn ka i t s m).
Theorem first_cycle n N k nn t w s m g l r :
 let ka:=level n in let b:=basePair ka k in
 let i:=i6K ka b in let a:=i4K ka b in
 i0K ka+1<=2*k -> 2*fourMore k<=N -> fitsK ka nn -> b+10<=nn ->
 token_floor ka a t -> gates ka i t ->
 childOK ka a (2+t) w -> childNumbers ka a (2+t) w s m ->
 (p4 (depth n)<=2*Z.of_nat (afterChild ka g))%Z ->
 let y:=upperRemainder ka s g in let G:=newGap ka i t s m in
 let W:=produced ka i t in let R:=nextRear ka y r in
 (p4 (depth n)<=3*Z.of_nat y)%Z /\
 (p4 (upperP ka)<=2*Z.of_nat (afterChild ka G))%Z /\
 (0<signedM ka (i+6) (S (S (2+t))) W)%Z /\
 exists u v, childNumbers ka (i+6) (S (S (2+t))) W u v /\
 ascent ka (pending ka N k l) (blocks ka a t) s m g r -[tm]->+
 ascent ka (pending ka N (fourMore k) l) (blocks ka (i+6) (S (S t))) u v G R.
Proof.
 intros ka b i a I J F D T E C H A y G W R.
 assert (U:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 destruct (carry_return n N k nn t w s m g l r I ltac:(unfold fourMore in J;lia)
   F ltac:(fold ka b;lia) T (proj1 (proj1 E)) C H A) as (B & L & c & P & Y).
 destruct (finish_cycle n N k nn t (upperReturn ka i t s m) l R c (upperP ka)
   I J F D E U L Y) as (Z0 & S0' & u & v & Num & Q).
 split;[exact B|]. split;[exact Z0|]. split;[exact S0'|].
 exists u,v. exact (conj Num (progress_trans _ _ _ _ P Q)).
Qed.

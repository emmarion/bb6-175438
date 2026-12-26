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
From L3 Require Import lin3e36_res lin3e20_zone lin3e36_resK lin3e213_pair lin3e115_entry lin3e222_child lin3e221_blocks lin3e221_place lin3e221_loop lin3e223_place lin3e223_token lin3e223_cycle lin3e224_rear lin3e227_above lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem reenter n N k nn t X y l r :
 let ka:=level n in let b:=basePair ka k in let i:=i6K ka b in
 i0K ka+1<=2*k -> 2*S k<=N -> fitsK ka nn -> b+4<=nn ->
 token_floor ka (i4K ka b) t -> enables ka i t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z -> 3<=y ->
 let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 exists c, underToken (pending ka N k l) (blocks ka (i4K ka b) t) X y r -[tm]->+ c /\
 PairInv n N (S k) (S t) (Placed w) l (savedRear y r) c.
Proof.
 intros ka b i I J F A T E U H w.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (place_above ka nn b t X y (pending ka N (S k) l) r K F A T E U H)
    as (V & c & P & W).
 split;[exact V|]. exists c. rewrite (split_pending _ _ _ _ I J).
 split;[exact P|]. unfold PairInv. cbv zeta. fold ka.
 rewrite (proj1 (base_next _ _ I)). split;[lia|exact (conj J W)].
Qed.
Theorem reenter_cycle n N k nn t X y l r :
 let ka:=level n in let b:=basePair ka k in let i:=i6K ka b in
 i0K ka+1<=2*k -> 2*fourMore k<=N -> fitsK ka nn -> b+10<=nn ->
 token_floor ka (i4K ka b) t -> gates ka i t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z -> 3<=y ->
 let w:=lowerGap ka i t X in let g:=cycleRear ka i t w in
 let src:=underToken (pending ka N k l) (blocks ka (i4K ka b) t) X y r in
 (p4 (upperP ka)<=2*Z.of_nat (afterChild ka g))%Z /\
 exists c s m,
 PairInv n N (S k) (S t) (Placed w) l (savedRear y r) c /\
 carryData ka i t s m /\ src -[tm]->+ c /\
 c -[tm]->+ ascent ka (pending ka N (fourMore k) l)
   (blocks ka (i+6) (S (S t))) s m g (savedRear y r).
Proof.
 intros ka b i I J F A T G U H w g src.
 destruct (reenter n N k nn t X y l r I ltac:(unfold fourMore in J;lia) F
   ltac:(fold ka b;lia) T (proj1 (proj1 G)) U H) as (V & c & P & W).
 assert (L:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 destruct (finish_cycle n N k nn t w l (savedRear y r) c (upperP ka)
   I J F A G L V W) as (B & _ & s & m & M & Q).
 split;[exact B|]. exists c,s,m. exact (conj W (conj M (conj P Q))).
Qed.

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
From L3 Require Import lin3e36_res lin3e36_resK lin3e213_pair lin3e137_cnt lin3e222_child lin3e221_place lin3e221_loop lin3e223_place lin3e223_token lin3e223_lower lin3e223_return lin3e223_cycle lin3e224_rear lin3e227_relay lin3e368_origin lin3e369_cycle lin3e369_relay lin3e370_start lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition remainderAt ka i t w s := upperRemainder ka s (cycleRear ka i t w).
Theorem prime n irr k nn t w l r c z :
 let ka:=level n in let N:=cntA (S n) irr in let b:=pairBase ka irr k in
 let i:=firstIndex irr k in let j:=nextEight i in let d:=twoExtra t in
 i0K ka+2<=i -> 2*(k+8)<=N -> fitsK ka nn -> b+18<=nn ->
 gates ka i t -> gates ka j d ->
 upperP ka+5<=z -> (2*p4 z<=Z.of_nat w)%Z ->
 slot n irr (S k) (S t) (Placed w) l r c ->
 exists s m dst, carryData ka i t s m /\
 let y:=remainderAt ka i t w s in
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka (cycleRear ka i t w))-upperCost (upperP ka) s)%Z /\
 c -[tm]->+ dst /\ RelayAt n irr (k+8) i t l (nextRear ka y r) dst.
Proof.
 intros ka N b i j d I J F Y A T S0 R H.
 assert (U:S (S (sizeM ka))<=z).
 { rewrite (proj1 (sizes_upper ka)) in S0. lia. }
 assert (Y1:pairBase (level n) irr k+10<=nn) by (unfold b,ka in Y;lia).
 destruct (finish_at n irr k nn t w l r c z I
    ltac:(fold N;unfold fourMore;lia) F Y1 A U R H)
   as (B & _ & s & m & C & Run).
 assert (L:i+8=firstIndex irr (fourMore k)) by (unfold i,firstIndex,fourMore;lia).
 assert (D:pairBase ka irr (fourMore k)=b+8) by (unfold b,pairBase;unfold i in I;lia).
 assert (J0:2*fourMore (fourMore k)<=N) by (unfold fourMore;lia).
 assert (I0:i0K ka+4<=firstIndex irr (fourMore k)) by lia.
 assert (Y0:pairBase ka irr (fourMore k)+10<=nn) by lia.
 destruct (seed_relay n irr (fourMore k) nn i t l r s m (cycleRear ka i t w) z
   I0 L J0 F Y0 A T C S0 B) as (Bounds & dst & Step & Next).
 exists s,m,dst. split;[exact C|]. split;[exact Bounds|].
 replace (k+8) with (fourMore (fourMore k)) by (unfold fourMore;lia).
 exact (conj (progress_trans _ _ _ _ Run Step) Next).
Qed.

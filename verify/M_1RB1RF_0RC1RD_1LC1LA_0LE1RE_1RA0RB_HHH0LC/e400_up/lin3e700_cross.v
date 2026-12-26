From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e115_entry lin3e137_cnt lin3e213_pair lin3e221_full lin3e221_loop lin3e223_cycle lin3e368_origin lin3e369_cycle lin3e36_res lin3e36_resK.
Import ListNotations.
From L3 Require Import lin3e221_place lin3e222_child lin3e222_five lin3e222_pair lin3e448_cross lin3e699_pin lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fourthArrival n irr k i t l r g :=
 let ka:=level n in
 before_merge ka (i+6) (S (S t)) (produced ka i t)
    (restAt ka irr (cntA (S n) irr) (fourMore k) l) (olderGap ka g r).
Theorem finish_partial n irr k nn t W l r c z :
 let ka:=level n in let N:=cntA (S n) irr in let b:=pairBase ka irr k in
 let i:=firstIndex irr k in
 i0K ka+2<=i -> 2*fourMore k<=N -> fitsK ka nn -> b+10<=nn ->
 fourthFailure ka i t -> S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_nat W)%Z ->
 slot n irr (S k) (S t) (Placed W) l r c ->
 let g:=cycleRear ka i t W in let w:=produced ka i t in
 (p4 z<=2*Z.of_nat (afterChild ka g))%Z /\
 arrival_data ka (i+6) (S (S t)) /\
 c -[tm]->+ fourthArrival n irr k i t l r g.
Proof.
 intros ka N b i I J F Y (A & B & C & D & _) U R H g w.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (ample_guard ka _ _ _ z K B ltac:(lia) R) as (O & V).
 destruct (pay_bound ka z g K U V) as (Pay & Bound).
 unfold fourMore in J.
 assert (L:forall h, k<=h -> i6K ka (pairBase ka irr h)=i+2*(h-k) /\
    pairBase ka irr h=b+2*(h-k) /\ i0K ka+2<=firstIndex irr h).
 { unfold b,pairBase,i6K,i,firstIndex in *;lia. }
 destruct (L (S k) ltac:(lia)) as (L1 & Y1 & I1).
 destruct (L (S (S k)) ltac:(lia)) as (L2 & Y2 & I2).
 destruct (L (S (S (S k))) ltac:(lia)) as (L3 & Y3 & I3).
 replace (2*(S k-k)) with 2 in L1 by lia.
 replace (2*(S (S k)-k)) with 4 in L2 by lia.
 replace (2*(S (S (S k))-k)) with 6 in L3 by lia.
 pose proof (unpack n irr (S k) _ _ _ _ _ ltac:(fold N;lia) H) as H0.
 rewrite <-L1 in B,O.
 destruct (complete_merge ka nn (pairBase ka irr (S k)) (S t) _ _ _ _ K F ltac:(lia) B O H0) as (_ & _ & x & P & State1).
 rewrite L1 in State1.
 pose proof (pack n irr (S k) _ _ l _ _ I1 ltac:(fold N;lia) State1) as S1.
 pose proof (unpack n irr (S (S k)) _ _ _ _ _ ltac:(fold N;lia) S1) as H1.
 rewrite <-L2 in C.
 destruct (placement ka nn (pairBase ka irr (S (S k))) (S t) _ _ _ _ K F ltac:(lia) C H1) as (_ & y & Q & State2).
 rewrite L2 in State2. fold w in State2.
 pose proof (pack n irr (S (S k)) _ _ l _ _ I2 ltac:(fold N;lia) State2) as S2.
 assert (E:firstIndex irr (S (S (S k)))=i+6) by (unfold i,firstIndex;lia).
 rewrite <-E in D.
 destruct (cross_placed n irr (S (S (S k))) _ _ _ _ _ nn J F ltac:(fold ka;lia) D S2) as (Z & Run).
 rewrite E in Z,Run.
 exact (conj Bound (conj Z (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q Run)))).
Qed.

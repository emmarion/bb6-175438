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
From L3 Require Import lin3e36_res lin3e212_short lin3e36_resK lin3e213_pair lin3e115_entry lin3e220_choice lin3e137_cnt lin3e222_child lin3e221_blocks lin3e221_place lin3e221_full lin3e221_loop lin3e222_values lin3e222_pair lin3e222_five lin3e223_cycle lin3e368_origin lin3e368_carry lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma unpack n irr k t p l r c :
 let ka:=level n in let N:=cntA (S n) irr in
 2*S k<=N -> slot n irr k t p l r c ->
 pairState ka (pairBase ka irr k) t p
 (two_more ka (pairBase ka irr k) (restAt ka irr N (S k) l)) r c.
Proof.
 intros ka N J (I & _ & H). rewrite <- (split_at _ _ _ _ _ I J). exact H.
Qed.
Lemma pack n irr k t p l r c :
 let ka:=level n in let N:=cntA (S n) irr in
 i0K ka+2<=firstIndex irr k -> 2*S k<=N ->
 pairState ka (pairBase ka irr k+2) t p (restAt ka irr N (S k) l) r c ->
 slot n irr (S k) t p l r c.
Proof.
 intros ka N I J H. unfold slot. fold ka. rewrite (proj2 (index_step _ _ _ I)).
 split;[unfold firstIndex in *;lia|exact (conj J H)].
Qed.
Theorem finish_at n irr k nn t W l r c z :
 let ka:=level n in let N:=cntA (S n) irr in let b:=pairBase ka irr k in
 let i:=firstIndex irr k in
 i0K ka+2<=i -> 2*fourMore k<=N -> fitsK ka nn -> b+10<=nn ->
 gates ka i t -> S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_nat W)%Z ->
 slot n irr (S k) (S t) (Placed W) l r c ->
 let g:=cycleRear ka i t W in let w:=produced ka i t in
 (p4 z<=2*Z.of_nat (afterChild ka g))%Z /\
 (0<signedM ka (i+6) (S (S (2+t))) w)%Z /\
 exists s m, childNumbers ka (i+6) (S (S (2+t))) w s m /\
 c -[tm]->+ ascent ka (restAt ka irr N (fourMore k) l)
   (blocks ka (i+6) (S (S t))) s m g r.
Proof.
 intros ka N b i I J F Y (A & B & C & D) U R H g w.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (next_test ka i t K A B C D) as T.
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
 pose proof (unpack n irr (S (S (S k))) _ _ _ _ _ J S2) as H2.
 rewrite <-L3 in D,T.
 destruct (carry_at ka nn (pairBase ka irr (S (S (S k)))) (S (S t)) w g _ r y K F ltac:(lia) D T Pay H2) as (Sign & s & m & Numbers & Path).
 rewrite L3 in Sign,Numbers,Path.
 split;[exact Bound|]. split;[exact Sign|]. exists s,m.
 exact (conj Numbers (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q Path))).
Qed.

From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e115_entry lin3e137_cnt lin3e20_zone lin3e213_pair lin3e221_blocks lin3e221_full lin3e221_loop lin3e223_cycle lin3e223_place lin3e223_token lin3e368_origin lin3e369_cycle lin3e36_res lin3e36_resK.
Import ListNotations.
From L3 Require Import lin3e221_place lin3e222_child lin3e222_five lin3e222_pair lin3e448_cross lin3e220_choice lin3e700_cross lin3e787_stop lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition afterFirst n irr k t W l r mode dst :=
 let ka:=level n in let N:=cntA (S n) irr in let i:=firstIndex irr k in
 let g:=cycleRear ka i t W in let rest:=olderGap ka g r in
 let funded:=(p4 (upperP ka)<=2*Z.of_nat (afterChild ka g))%Z in
 match mode with
 | CrossOne=>False
 | CrossTwo=>slot n irr (S k) (S t) (Placed W) l r dst
 | MergeTwo=>arrival_data ka (i+2) (S t) /\
   dst=before_merge ka (i+2) (S t) W (restAt ka irr N (S (S k)) l) r
 | CrossThree=>funded /\ slot n irr (S (S k)) (S t)
    (Returned (countM ka (i+2) (S (2+t)))) l rest dst
 | CrossFour=>funded /\ slot n irr (S (S (S k))) (S (S t)) (Placed (produced ka i t)) l rest dst
 | MergeFour=>funded /\ arrival_data ka (i+6) (S (S t)) /\ dst=fourthArrival n irr k i t l r g
 end.
Theorem run_after_first n irr k nn t W l r c mode :
 let ka:=level n in let N:=cntA (S n) irr in let b:=pairBase ka irr k in
 let i:=firstIndex irr k in
 i0K ka+2<=i -> 2*fourMore k<=N -> fitsK ka nn -> b+10<=nn ->
 stopSpec ka i t mode -> enables ka i t -> (2*p4 (upperP ka)<=Z.of_nat W)%Z ->
 slot n irr (S k) (S t) (Placed W) l r c ->
 exists dst,c -[tm]->* dst /\ afterFirst n irr k t W l r mode dst.
Proof.
 intros ka N b i I J F Y Test Enabled R H.
 set (z:=upperP ka). set (g:=cycleRear ka i t W). set (w:=produced ka i t).
 assert (U:S (S (sizeM ka))<=z).
 { unfold z. rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 destruct mode.
 - exfalso. exact (Test Enabled).
 - exists c. split;[apply evstep_refl|exact H].
 - assert (E:firstIndex irr (S k)=i+2) by (unfold i,firstIndex;lia).
   assert (D:enables ka (firstIndex irr (S k)) (S t)) by (rewrite E;exact (proj1 (proj2 Test))).
   destruct (cross_placed n irr (S k) _ _ _ _ _ nn ltac:(fold N;unfold fourMore in J;lia)
     F ltac:(fold ka;unfold b,pairBase in *;lia) D H) as (Z & Run).
   rewrite E in Z,Run. eexists. split;[exact (progress_evstep _ _ _ Run)|exact (conj Z eq_refl)].
 - destruct Test as (_ & B & _).
   assert (K:3<=ka) by (unfold ka,level;lia).
   destruct (ample_guard ka _ _ _ z K B ltac:(lia) R) as (O & V).
   destruct (pay_bound ka z g K U V) as (Pay & Bound).
   unfold fourMore in J.
   assert (L1:i6K ka (pairBase ka irr (S k))=i+2) by (unfold i6K,pairBase,i,firstIndex in *;lia).
   assert (I1:i0K ka+2<=firstIndex irr (S k)) by (unfold i,firstIndex in *;lia).
   pose proof (unpack n irr (S k) _ _ _ _ _ ltac:(fold N;lia) H) as H0.
   rewrite <-L1 in B,O.
   destruct (complete_merge ka nn (pairBase ka irr (S k)) (S t) _ _ _ _ K F
    ltac:(unfold b,pairBase,i6K in *;lia) B O H0) as (_ & _ & x & P & State1).
   rewrite L1 in State1.
   pose proof (pack n irr (S k) _ _ l _ _ I1 ltac:(fold N;lia) State1) as S1.
   exists x. exact (conj (progress_evstep _ _ _ P) (conj Bound S1)).
 - destruct Test as (_ & B & C & _).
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
   exists y. exact (conj (progress_evstep _ _ _ (progress_trans _ _ _ _ P Q)) (conj Bound S2)).
 - destruct (finish_partial n irr k nn t W l r c z I J F Y Test U R H) as (Bound & Z & Run).
   eexists. exact (conj (progress_evstep _ _ _ Run) (conj Bound (conj Z eq_refl))).
Qed.

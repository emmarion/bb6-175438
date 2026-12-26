From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e36_res lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3e196_born lin3e36_resK lin3e361_train lin3e361_end lin3e361_merge lin3e361_zero lin3e213_contact lin3e361_join lin3e360_open lin3e359_end lin3e360_pair lin3e360_head lin3e360_gap lin3e365_start lin3e360_next lin3e360_range lin3e360_drop lin3e361_rear lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition anchored ka a v c b g :=
 let q:=PK ka in
 birth_cost (P0K ka) c /\ c<=4 /\
 Z.of_nat b=leftE ka 4 c v /\ Z.of_nat g=creditA ka 4 a c /\
 short_space q g /\ long_space q b /\
 Z.of_nat (zerosE q g b)=(Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g)%Z /\
 (12*p4 (sizeE q)<=Z.of_nat (remainE q g b))%Z.
Theorem anchor_eight m Fb R nn a v h :
 let ka:=S m+2 in
 5<=i0K ka -> fitsK ka nn -> a+4<=nn -> i0K ka+a=6 ->
 (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 exists c b g, anchored ka a v c b g /\
 start4_at m Fb R v h -[tm]->+ stack8 m Fb R a g b h.
Proof.
 intros ka J F A I V. assert (H:3<=ka) by (unfold ka;lia).
 destruct (early_descent ka 4 v H J (Z.le_trans _ _ _ (funds_next ka H) V))
   as (c & y & b & B & C & (Y & _) & (E & _) & T).
 pose proof (proj1 (early_bounds ka 4 c H J B)) as L. rewrite <-Y in L.
 destruct (next_base ka nn a y H F ltac:(lia) L) as ((U & _) & Next).
 rewrite Y in U. rewrite I in Next.
 destruct (one_paid ka nn 4 a c y H J (eq_sym I) F ltac:(lia) B C Y U)
   as (g & G & (Lo & _) & _ & Fresh).
 destruct (both_spaces ka nn 4 a c b v g H J F A B G Lo V E) as (P & Q).
 destruct (short_zero _ _ _ P Q) as (Bound & Step).
 exists c,b,g. split.
 - exact (conj B (conj C (conj E (conj G (conj P (conj Q Bound)))))).
 - unfold start4_at. fold ka. rewrite take_pair by
     (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia).
   eapply progress_trans;[exact (T _ _)|].
   rewrite take_pair by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia).
   eapply progress_trans;[exact (Next _ _)|].
   eapply evstep_progress_trans;[exact (Fresh _ _)|].
   unfold freshAt,stack8. fold ka.
   replace (baseE ka) with (S (PK ka)) by (unfold baseE,PK;lia). exact (Step _ _ _).
Qed.

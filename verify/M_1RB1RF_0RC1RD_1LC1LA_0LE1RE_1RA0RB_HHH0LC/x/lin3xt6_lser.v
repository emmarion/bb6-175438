From L3 Require lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e221_loop lin3e224_class lin3e227_relay lin3e308_test lin3e368_origin lin3e36_res lin3e37_lean lin3e478_seed lin3e787_stop lin3e83_law lin3e92_crossz lin3e92_inv lin3f01_enter lin3f01_tight lin3f11_trail lin3f11_walk lin3h05_origin lin3h94_fold lin3h94_tail.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e92_crossz lin3e224_class lin3e787_stop lin3f01_tight lin3f01_enter.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3e699_pin.measured.
From L3 Require Import lin3e478_seed lin3f01_tight lin3f11_walk lin3f11_trail lin3h94_tail lin3h94_fold lin3h05_origin lin3e224_class lin3e227_relay.
Local Open Scope nat_scope.
From L3 Require lin3v09_head lin3v21_three.
From L3 Require Import lin3v21_tight.
Local Open Scope nat_scope.
(* lin3xt6_lser: lin3x38_tser.series_threeO (CrossThree, either origin) with the exact room of the closing gap for the price of a full or slack head: the head is slack / full (seriesW) or a LEAN unit (seriesT). *)
Theorem series_threeL o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let t:=S d in
 let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*k+12<=cntA m o ->
 lin3e787_stop.stopSpec ka j d lin3e787_stop.CrossThree ->
 lin3v09_head.exactRoom ka i t g -> (L6K ka<=g)%N ->
 ((seriesW ka g t (tailSeedO o m+1) u (trlO ka i t g [] (finalPlanO o n h)) \/
   seriesT ka (lin3v21_three.leanGap ka i t g) t (tailSeedO o m+1) u (trlO ka i t g [] (finalPlanO o n h)) /\ (14<tokJ ka (i+2) (t+2))%Z) /\
  1<=u /\ 2*t+2*u<=cntA m o+2 /\ i=j+2) /\
 (4<=a /\ firstIndex o h=i0K ka+a /\ expOK i (2+t) /\ (2^pK ka<=1280*Yq ka i (2+t))%Z) /\ valOKh ka (j+2) (2+t).
Proof.
 intros ka m k j d h t a u i L Room2 Test Ar Pay.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (Facts:4<=a /\ firstIndex o h=i0K ka+a /\ i=j+2 /\ 2*t<=firstIndex o h+2).
 { apply correct_dateO in L.
   unfold i,a,t,trailIndexO,pairBase,firstIndex,h,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (A4 & X & Ei & Td).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V0.
 assert (V:valOKh ka (j+2) (2+t)) by (apply V0;unfold t;lia).
 unfold largeExp in Lg.
 pose proof Test as (_ & ((_ & En) & _) & Bad).
 assert (Ex:expOK i (2+t)) by (unfold expOK,t;lia).
 assert (P2:(2^pK ka<=1280*Yq ka i (2+t))%Z).
 { apply (lin3f01_enter.cross_fail ka i t K);[|exact Ex|].
   - replace (i+2) with (j+4) by lia. apply V0. unfold t. lia.
   - replace (i+2) with (j+4) by lia. exact Bad. }
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 split;[|split;[exact (conj A4 (conj X (conj Ex P2)))|exact V]].
 assert (N:2*h+4<=cntA m o) by (unfold h;lia).
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 split;[|split;[exact U|split;[unfold firstIndex in *;lia|exact Ei]]].
 unfold finalPlanO. fold m ka u.
 destruct u as [|v] eqn:Eu;[lia|]. replace (S v-1) with v by lia.
 pose proof (count_tight ka i t _ _ v B D Ex H P2) as Ct.
 assert (Ex1:expOK i (t+1)) by (unfold expOK in *;lia).
 assert (C:(capK ka<=tokJ ka i (t+1))%Z).
 { rewrite <-Ei in En.
   assert (E2:(0<=lin3e134_tok.expZ i (2+t))%Z) by (unfold lin3e134_tok.expZ,expOK in *;lia).
   pose proof (proj1 (lin3e134_tok.cross_Y ka ltac:(lia) i (2+t) ltac:(lia) E2) En) as Y2.
   pose proof (lin3e134_tok.Yq_j1 ka K i (t+1) ltac:(lia)
     ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) as J1.
   apply (proj2 (lin3e134_tok.cross_Y ka ltac:(lia) i (t+1) ltac:(lia)
     ltac:(unfold lin3e134_tok.expZ,expOK in *;lia))).
   replace (S (t+1)) with (2+t) in J1 by lia. lia. }
 destruct (le_lt_dec (firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2) t) as [Le|Lt].
 { left. exact (plan_seriesW ka _ _ v i t g K B D Ct (or_introl Le) H Ex1 Pay C). }
 destruct (firstTag ka (tailOffsetO o m) (tailSeedO o m) v) as [p|] eqn:Tg.
 - right. unfold lin3v21_three.leanGap. exact (plan_seriesT ka _ _ v i t g p K B D ltac:(lia) Tg (or_intror Ar) H Ex1 Pay C).
 - left. exact (plan_seriesW ka _ _ v i t g K B D Ct (or_intror Tg) H Ex1 Pay C).
Qed.
Theorem facts_threeL o n Q :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let t:=S d in
 let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*k+12<=cntA m o ->
 lin3e787_stop.stopSpec ka j d lin3e787_stop.CrossThree ->
 (4<=a /\ firstIndex o h=i0K ka+a /\ expOK i (2+t) /\ (2^pK ka<=1280*Yq ka i (2+t))%Z) /\ valOKh ka (j+2) (2+t).
Proof.
 intros ka m k j d h t a u i L Room2 Test.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (Facts:4<=a /\ firstIndex o h=i0K ka+a /\ i=j+2 /\ 2*t<=firstIndex o h+2).
 { apply correct_dateO in L.
   unfold i,a,t,trailIndexO,pairBase,firstIndex,h,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (A4 & X & Ei & Td).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V0.
 assert (V:valOKh ka (j+2) (2+t)) by (apply V0;unfold t;lia).
 unfold largeExp in Lg.
 pose proof Test as (_ & ((_ & En) & _) & Bad).
 assert (Ex:expOK i (2+t)) by (unfold expOK,t;lia).
 assert (P2:(2^pK ka<=1280*Yq ka i (2+t))%Z).
 { apply (lin3f01_enter.cross_fail ka i t K);[|exact Ex|].
   - replace (i+2) with (j+4) by lia. apply V0. unfold t. lia.
   - replace (i+2) with (j+4) by lia. exact Bad. }
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 split;[exact (conj A4 (conj X (conj Ex P2)))|exact V].
Qed.

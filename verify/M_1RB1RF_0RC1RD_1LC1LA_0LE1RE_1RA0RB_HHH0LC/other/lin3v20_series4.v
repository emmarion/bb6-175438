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
Theorem series_fourO o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S k)) in let t:=S (S d) in
 let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*k+12<=cntA m o ->
 lin3e787_stop.stopSpec ka j d lin3e787_stop.CrossFour ->
 ((2^pK ka<=1280*Yq ka i (1+t))%Z \/ (4*2^pK ka<=3840*Yq ka i (2+t))%Z) ->
 (L6K ka<=g)%N ->
 seriesW ka g t (tailSeedO o m+1) u (trlO ka i t g [] (finalPlanO o n h)) /\
 1<=u /\ 2*t+2*u<=cntA m o+2 /\ i=j+4.
Proof.
 intros ka m k j d h t a u i L Room2 Test Ar Pay.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (Facts:4<=a /\ firstIndex o h=i0K ka+a /\ i=j+4 /\ 2*t<=firstIndex o h+2).
 { apply correct_dateO in L.
   unfold i,a,t,trailIndexO,pairBase,firstIndex,h,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (A4 & X & Ei & Td).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V.
 unfold largeExp in Lg.
 assert (Ex:expOK i (2+t)) by (unfold expOK,t;lia).
 pose proof Test as (_ & _ & Three & Bad).
 assert (J1:forall i c,2<=c -> (0<=lin3e134_tok.expZ i (S c))%Z ->
   (256*Yq ka i (S c)=1021*Yq ka i c)%Z) by (intros i' c;apply (lin3e134_tok.Yq_j1 ka K)).
 pose proof (J1 i (2+S d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B1.
 change (S (2+S d)) with (2+t) in B1. change (2+S d) with (1+t) in B1.
 assert (Price:(2^pK ka<=1280*Yq ka i (2+t))%Z).
 { apply (cross_fail ka i t K);[|exact Ex|].
   - replace (i+2) with (j+6) by lia. apply V. lia.
   - replace (i+2) with (j+6) by lia. exact Bad. }
 assert (N:2*h+4<=cntA m o) by (unfold h;lia).
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 split;[|split;[exact U|split;[unfold firstIndex in *;lia|exact Ei]]].
 unfold finalPlanO. fold m ka u.
 destruct u as [|v] eqn:Eu;[lia|]. replace (S v-1) with v by lia.
 pose proof (count_tight ka i t _ _ v B D Ex H Price) as Ct.
 assert (Sl:firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2<=t \/
            firstTag ka (tailOffsetO o m) (tailSeedO o m) v=None).
 { destruct (le_lt_dec (firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2) t) as [Le|Lt];[left;exact Le|].
   destruct Ar as [Ar|Ar].
   - assert (E1:expOK i (2+(t-1))) by (unfold expOK in *;unfold t;lia).
     assert (Y1:(2^pK ka<=1280*Yq ka i (2+(t-1)))%Z) by (replace (2+(t-1)) with (1+t) by (unfold t;lia);exact Ar).
     pose proof (count_tight ka i (t-1) _ _ v B D E1 H Y1). lia.
   - right. destruct (all_schedules ka (tailOffsetO o m) (tailSeedO o m) v B D) as (_ & (Hx & _) & _).
     unfold firstTag. apply tag_full;[exact Hx|].
     replace (firstCount ka (tailOffsetO o m) (tailSeedO o m) v+1) with t by lia.
     exact (price_full ka i t (start_at ka (tailOffsetO o m)+8*Z.of_nat v) Ex ltac:(unfold t;lia) Hx Ar). }
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;lia).
 assert (C:(capK ka<=tokJ ka i (t+1))%Z).
 { destruct Three as (_ & C). rewrite Ei. replace (t+1) with (2+S d) by (unfold t;lia). exact C. }
 exact (plan_seriesW ka _ _ v i t g K B D Ct Sl H Exp Pay C).
Qed.
Lemma head_casesO o n h a t :
 let k:=level n in let i:=i0K k+(a-2) in
 4<=a -> 1<=t -> firstIndex o h=i0K k+a -> 2*h+4<=cntA (S n) o ->
 expOK i (2+t) ->
 ((2^pK k<=1280*Yq k i (1+t))%Z \/ (4*2^pK k<=3840*Yq k i (2+t))%Z) ->
 headFitsO o n h t.
Proof.
 intros k i A T X N E Y. unfold headFitsO. fold k.
 set (m:=S n) in *. set (u:=turnsLeftO o m h) in *.
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_specO o m h N) as (U & L). fold u in U,L.
 assert (Z:cntA m o+origin o=i0K k+a+2*u+leftCountO o m)
   by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 destruct u as [|v];[lia|]. replace (S v-1) with v by lia.
 destruct Y as [Y|Y].
 - apply slack_room.
   assert (E1:expOK i (2+(t-1))) by (unfold expOK in *;lia).
   replace (1+t) with (2+(t-1)) in Y by lia.
   pose proof (count_tight k i (t-1) _ _ v B D E1 H Y). lia.
 - exact (room_full k i t _ _ v B D E H Y).
Qed.
Theorem head_fourO o n Q :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S k)) in let t:=S (S d) in
 let a:=trailIndexO ka o h in let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*k+12<=cntA m o ->
 ((2^pK ka<=1280*Yq ka i (1+t))%Z \/ (4*2^pK ka<=3840*Yq ka i (2+t))%Z) ->
 headFitsO o n h t.
Proof.
 intros ka m k d h t a i L Room2 Ar.
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (Facts:4<=a /\ firstIndex o h=i0K ka+a /\ expOK i (2+t)).
 { apply correct_dateO in L.
   unfold expOK,i,a,t,trailIndexO,pairBase,firstIndex,h,k,pairsO,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (A4 & X & Ex).
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;fold m;lia).
 exact (head_casesO o n h a t A4 ltac:(unfold t;lia) X N Ex Ar).
Qed.

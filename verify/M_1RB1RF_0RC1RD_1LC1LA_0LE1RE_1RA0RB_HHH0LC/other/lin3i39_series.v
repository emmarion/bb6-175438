From L3 Require lin3e108_l1s lin3e137_cnt lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e224_class lin3e227_relay lin3e308_test lin3e368_origin lin3e36_res lin3e37_lean lin3e478_seed lin3e83_law lin3e92_crossz lin3e92_inv lin3f01_enter lin3f01_tight lin3f11_trail lin3f11_walk lin3h05_origin lin3h94_fold lin3h94_tail.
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
From L3 Require Import lin3e227_relay lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_cycle lin3e221_blocks lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e92_crossz lin3e224_class lin3f01_tight lin3f01_enter.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3e699_pin.measured.
From L3 Require Import lin3e478_seed lin3f01_tight lin3f11_walk lin3f11_trail lin3h94_tail lin3h94_fold lin3h05_origin lin3e224_class lin3e227_relay.
Local Open Scope nat_scope.
Theorem series_one o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 gates ka (indexO o Q+8) (S (S (countO o Q))) ->
 ~enables ka j d -> (4*2^pK ka<=3840*Yq ka i (2+d))%Z ->
 (L6K ka<=g)%N ->
 seriesW ka g d (tailSeedO o m+1) u (trlO ka i d g [] (finalPlanO o n k)) /\
 1<=u /\ 2*d+2*u<=cntA m o+2 /\ i+2=j.
Proof.
 intros ka m k j d a u i L Count Gt Bad Full Pay.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
 assert (Facts:4<=a /\ firstIndex o k=i0K ka+a /\ i+2=j /\ 2*d<=firstIndex o k /\ indexO o Q+8+6=i).
 { apply correct_dateO in L.
   unfold i,a,trailIndexO,pairBase,firstIndex,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (A4 & X & Ei & Td & Eb).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V.
 assert (Ex:expOK i (2+d)) by (unfold largeExp in Lg;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+d))%Z).
 { apply (cross_fail ka i d K);[rewrite Ei;apply V;lia|exact Ex|rewrite Ei;exact Bad]. }
 assert (N:2*k+4<=cntA m o) by lia.
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m k N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 split;[|split;[exact U|split;[unfold firstIndex in *;lia|exact Ei]]].
 unfold finalPlanO. fold m ka u.
 destruct u as [|v] eqn:Eu;[lia|]. replace (S v-1) with v by lia.
 pose proof (count_tight ka i d _ _ v B D Ex H Price) as Ct.
 assert (Sl:firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2<=d \/
            firstTag ka (tailOffsetO o m) (tailSeedO o m) v=None).
 { destruct (le_lt_dec (firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2) d) as [Le|Lt];[left;exact Le|].
   right. destruct (all_schedules ka (tailOffsetO o m) (tailSeedO o m) v B D) as (_ & (Hx & _) & _).
   unfold firstTag. apply tag_full;[exact Hx|].
   replace (firstCount ka (tailOffsetO o m) (tailSeedO o m) v+1) with d by lia.
   exact (price_full ka i d (start_at ka (tailOffsetO o m)+8*Z.of_nat v) Ex ltac:(lia) Hx Full). }
 assert (Exp:expOK i (d+1)) by (unfold expOK in *;lia).
 assert (C:(capK ka<=tokJ ka i (d+1))%Z).
 { destruct Gt as (_ & _ & _ & (En & _)). rewrite Eb in En.
   exact (proj2 (enable_down ka i _ (d+1) K En ltac:(unfold d,twoExtra;lia))). }
 exact (plan_seriesW ka _ _ v i d g K B D Ct Sl H Exp Pay C).
Qed.

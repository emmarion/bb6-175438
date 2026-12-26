(* lin3xm9_ser: the trail series of CrossTwo over either origin, its head slack / full (seriesW) or a lean unit in the closing gap (seriesT).  From lin3h96_series.series_gen and the case split of lin3xj2_ser.series_leanO. *)
From L3 Require lin3v09_head lin3v21_tight lin3v21_fser.
From L3 Require lin3e108_l1s lin3e137_cnt lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e224_class lin3e227_relay lin3e308_test lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e478_seed lin3e83_law lin3e92_crossz lin3e92_inv lin3f01_enter lin3f01_tight lin3f11_child lin3f11_trail lin3f11_walk lin3h05_origin lin3h94_fold lin3h94_tail.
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
From L3 Require Import lin3e227_relay lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_cycle lin3e221_blocks lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3e92_crossz lin3e224_class lin3f01_tight lin3f01_enter.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e478_seed lin3f01_tight lin3f11_walk lin3f11_trail lin3f11_child lin3h94_tail lin3h94_fold lin3h05_origin lin3e224_class lin3e227_relay.
Local Open Scope nat_scope.
From L3 Require Import lin3v09_head lin3v21_tight lin3v21_fser lin3e35_kap lin3e93_sweep lin3e83_law.
Local Open Scope nat_scope.
Theorem series_twoL o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 enables ka j d -> ~enables ka (j+2) (S d) -> exactRoom ka (i0K ka+(a-2)) (S d) g ->
 (L6K ka<=g)%N ->
 (seriesW ka g (S d) (tailSeedO o m+1) u (trlO ka (i0K ka+(a-2)) (S d) g [] (finalPlanO o n h)) \/
  seriesT ka (leanGap ka (i0K ka+(a-2)) (S d) g) (S d) (tailSeedO o m+1) u (trlO ka (i0K ka+(a-2)) (S d) g [] (finalPlanO o n h)) /\ (14<tokJ ka (i0K ka+(a-2)+2) (S d+2))%Z) /\
 1<=u /\ 2*S d+2*u<=cntA m o+2.
Proof.
 intros ka m k j d h a u L Count En Bad Full Pay.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
 assert (Facts:4<=a /\ firstIndex o h=i0K ka+a /\ i0K ka+(a-2)=j /\ 2*S d<=firstIndex o h).
 { apply correct_dateO in L.
   unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (A4 & X & Ei & Td).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V.
 rewrite <-Ei in Bad,Lg,V,En.
 set (i:=i0K ka+(a-2)) in *.
 assert (Ex:expOK i (2+S d)) by (unfold largeExp in Lg;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S d))%Z).
 { apply (cross_fail ka i (S d) K);[apply V;lia|exact Ex|exact Bad]. }
 assert (N:2*h+4<=cntA m o) by (unfold h;lia).
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 split;[|split;[exact U|unfold firstIndex in *;lia]].
 unfold finalPlanO. fold m ka u.
 destruct u as [|v] eqn:Eu;[lia|]. replace (S v-1) with v by lia.
 pose proof (count_tight ka i (S d) _ _ v B D Ex H Price) as Ct.
 assert (Exp:expOK i (S d+1)) by (unfold expOK in *;lia).
 assert (C:(capK ka<=tokJ ka i (S d+1))%Z).
 { replace (S d+1) with (2+d) by lia. exact (proj2 En). }
 destruct (le_lt_dec (firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2) (S d)) as [Le|Lt].
 { left. exact (plan_seriesW ka _ _ v i (S d) g K B D Ct (or_introl Le) H Exp Pay C). }
 destruct (firstTag ka (tailOffsetO o m) (tailSeedO o m) v) as [p|] eqn:Tg.
 - right. unfold leanGap. exact (plan_seriesT ka _ _ v i (S d) g p K B D ltac:(lia) Tg (or_intror Full) H Exp Pay C).
 - left. exact (plan_seriesW ka _ _ v i (S d) g K B D Ct (or_intror Tg) H Exp Pay C).
Qed.

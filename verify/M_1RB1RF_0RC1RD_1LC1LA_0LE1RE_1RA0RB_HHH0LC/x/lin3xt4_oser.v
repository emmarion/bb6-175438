From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3d28_dd lin3e105_skel lin3e108_l1s lin3e137_cnt lin3e20_zone lin3e213_train lin3e216_room lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e224_class lin3e224_rear lin3e227_relay lin3e308_test lin3e331_unit lin3e35_kap lin3e368_origin lin3e36_res lin3e36_resK lin3e37_lean lin3e395_band lin3e51_sweepv lin3e703_balance lin3e703_open lin3e704_size lin3e707_cost lin3e707_token lin3e707_train lin3e709_walk lin3e714_reserve lin3e83_law lin3e92_crossz lin3e92_inv lin3e93_sweep lin3f01_enter lin3f01_tight lin3f10_guard lin3f10_stage lin3f11_trail lin3f11_walk lin3f14_child lin3f16_price lin3h05_origin lin3h94_fold lin3h94_tail lin3h96_series lin3i03_fold lin3i03_lead lin3i03_meter lin3i03_walk lin3i39_tail lin3i39_walk lin3i44_pass lin3r_rules lin3v21_tight lin3v21_walk lin3x75_room lin3x75_tail lin3x75_pass.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3d28_dd lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_cycle lin3e223_place lin3e224_rear lin3e221_blocks lin3e308_test lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3e703_open lin3e703_balance lin3e704_size lin3e92_crossz lin3e224_class lin3f01_tight lin3f01_enter lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e331_unit lin3f01_tight lin3e707_train lin3f10_guard lin3f11_walk lin3f11_trail lin3e213_train lin3e216_room lin3f14_child lin3f10_stage lin3e709_walk lin3e714_reserve lin3e707_token lin3e707_cost lin3e227_relay lin3e223_place lin3e20_zone lin3h05_origin lin3h94_tail lin3h94_fold lin3h96_series lin3i39_walk lin3f16_price lin3e704_size lin3e703_open lin3e703_balance lin3e224_rear lin3e223_cycle lin3i03_meter lin3i03_walk lin3i03_fold lin3i03_lead lin3i44_pass lin3v21_tight lin3v21_walk lin3x75_room lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent upperP.
(* lin3xt4_oser (written by work/lin3xt4/gen/gen_oser.py): copy of lin3x75_pass.series_one_any, CrossOne trail, for a LEAN trail head only:
   the two premises on firstCount / firstTag (what lin3v21_three.leanHead says) leave only the seriesT case.  Level a variable, any origin o. *)
Theorem series_one_lean o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 gates ka (indexO o Q+8) (S (S (countO o Q))) ->
 ~enables ka j d ->
 (L6K ka<=g)%N -> (3*p4 (upperP ka)<=Z.of_N g+2)%Z ->
 d<firstCount ka (tailOffsetO o m) (tailSeedO o m) (u-1)+2 -> firstTag ka (tailOffsetO o m) (tailSeedO o m) (u-1)<>None ->
 (seriesT ka (lin3x75_pass.leanGap ka i d g) d (tailSeedO o m+1) u (trlO ka i d g [] (finalPlanO o n k)) /\ (14<tokJ ka (i+2) (d+2))%Z) /\
 1<=u /\ 2*d+2*u<=cntA m o+2 /\ i+2=j.
Proof.
 intros ka m k j d a u i L Count Gt Bad Pay Pay3 Lc1 Lt1.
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
 assert (Exp:expOK i (d+1)) by (unfold expOK in *;lia).
 assert (C:(capK ka<=tokJ ka i (d+1))%Z).
 { destruct Gt as (_ & _ & _ & (En & _)). rewrite Eb in En.
   exact (proj2 (enable_down ka i _ (d+1) K En ltac:(unfold d,twoExtra;lia))). }
 try (replace (S v-1) with v in Lc1,Lt1 by lia).
 destruct (firstTag ka (tailOffsetO o m) (tailSeedO o m) v) as [p|] eqn:Tg.
 - unfold lin3x75_pass.leanGap.
   exact (plan_seriesT ka _ _ v i d g p K B D ltac:(lia) Tg (or_intror (room_token ka i d g K ltac:(unfold d,twoExtra;lia) Ex Price Pay3)) H Exp Pay C).
 - exfalso. exact (Lt1 eq_refl).
Qed.

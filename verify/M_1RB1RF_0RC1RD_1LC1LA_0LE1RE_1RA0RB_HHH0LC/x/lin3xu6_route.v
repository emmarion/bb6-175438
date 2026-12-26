From BusyCoq Require BB62 Helper TM.
From L3 Require lin3v21_three.
From L3 Require lin3e105_skel lin3e111_marg lin3e17_law lin3e51_sweepv lin3e714_train lin3e757_bound lin3i08_pass lin3v09_head lin3v09_site lin3v16_word.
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
From L3 Require Import lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e223_place lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e92_crossz lin3e96_ind lin3e224_class lin3e787_stop lin3f01_tight lin3f01_trail lin3f01_enter lin3e699_guard lin3e699_pin lin3f01_site lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits measured.
From L3 Require Import lin3e478_moves lin3e331_unit lin3f01_tight lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e787_stop lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child lin3e731_render lin3e136_foldv lin3e51_wakef lin3v21_tight lin3v21_walk.
Local Open Scope nat_scope.
Local Transparent lin3f01_trail.headFits.
From L3 Require lin3xt6_core lin3xt6_route lin3xp0_three lin3xp0_site lin3xp0_read lin3v16_threes lin3f15_child lin3h94_tail lin3h94_fold lin3e706_single lin3e712_rest lin3e220_choice lin3e223_token lin3e91_chain lin3e699_guard.
From L3 Require Import lin3xt6_core lin3xt6_route.
From L3 Require Import lin3e220_choice lin3e223_token lin3e91_chain lin3e712_rest lin3e699_guard lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque previousGaps.
From L3 Require Import lin3e709_render lin3xu6_core.
From L3 Require lin3xm8_core lin3v21_fser.
(* lin3xu6_route: the two DEAD-TRAIN stops with a LEAN trail head, ONCE FOR EVERY ROUTE (stage lin3xt6's interface; any Route o n: pinch, fold, child, line).
   dead_route: lean head, six-gap, dead train with word w (CROSSTWO);  word_route: the same with a frozen word behind the train (CROSSFOUR). *)
Definition deadW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+PK (level n)+4-(lin3h94_tail.tailSeedO o (S n)+1)-rt_x RT.
Definition deadP {o n} (RT:Route o n) u t c (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) KV (rt_x RT) (deadW RT u t) c e.
Definition wordW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+PK (level n)+(2*PK (level n)+3)+5-(lin3h94_tail.tailSeedO o (S n)+1).
Definition wordP {o n} (RT:Route o n) u t c (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) K1 (1-rt_x RT) (wordW RT u t) c e.
Local Notation leanGap := lin3v21_fser.leanGap.
Theorem dead_route o n (RT:Route o n) Fb h a t (w:N) R Rr :
 let m:=S n in let k:=level n in let u:=lin3h94_tail.turnsLeftO o m h in let gl:=leanGap k (i0K k+(a-2)) t (L6K k) in
 4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o -> 1<=t -> 2*t+2*u<=cntA m o+2 -> 4<=u ->
 seriesT k gl t (lin3h94_tail.tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t (L6K k) [] (plan k (lin3h94_tail.tailOffsetO o m) (u-1))) ->
 (14<tokJ k (i0K k+(a-2)+2) (t+2))%Z -> (p4 (P0K k)<=Z.of_N gl)%Z ->
 (p4 (P0K k)<=Z.of_N w<=64*p4 (upperP k))%Z ->
 den R 0inf=wordSide k (OFull (w,[])) (den Rr 0inf) ->
 rt_land RT Fb h a t (L6K k) R (deadP RT u t (lin3e105_skel.rN w)) Rr.
Proof.
 intros m k u gl A4 Xa N T1 Sm U4 Ser T14 Lr Wb HR.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (count_smallO o n) as Cs. fold m k in Cs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold k m in Sz,Tag.
 destruct (lin3xm8_core.lean_gap_left k (i0K k+(a-2)) t K Lr T14) as (Gl1 & Gl2). fold gl in Gl1,Gl2.
 apply (rt_open RT);[exact A4|exact Xa|exact N|]. fold k. intros d0 D0.
 destruct (lean_two (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t gl _ w d0 X1 Xf R0 R1 K Ser ltac:(lia) ltac:(lia) ltac:(lia) Sz (conj Lr Gl1) Gl2 Wb D0)
   as (q & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold deadP,deadW. fold k m. replace (rt_w RT+u*(PK k+3)+t+PK k+4-(lin3h94_tail.tailSeedO o m+1)-rt_x RT) with q by lia. exact M.
 - exact (Eq R _ HR).
Qed.
Theorem word_route o n (RT:Route o n) Fb h a t (w cr:N) R Rr :
 let m:=S n in let k:=level n in let u:=lin3h94_tail.turnsLeftO o m h in let gl:=leanGap k (i0K k+(a-2)) t (L6K k) in let p:=2*PK k+3 in
 4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o -> 1<=t -> 2*t+2*u<=cntA m o+2 -> 4<=u ->
 seriesT k gl t (lin3h94_tail.tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t (L6K k) [] (plan k (lin3h94_tail.tailOffsetO o m) (u-1))) ->
 (14<tokJ k (i0K k+(a-2)+2) (t+2))%Z -> (p4 (P0K k)<=Z.of_N gl)%Z ->
 (p4 (P0K k)<=Z.of_N w<=64*p4 (upperP k))%Z -> lin3e105_skel.rN w=3 ->
 bchk p cr=true -> (p4 (P0K k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z ->
 den R 0inf=wordSide k (OFull (w,[])) (itemV (Bword (PK k) cr) (den Rr 0inf)) ->
 rt_land RT Fb h a t (L6K k) R (wordP RT u t (lin3e105_skel.rN (cr-bneed p))) Rr.
Proof.
 intros m k u gl p A4 Xa N T1 Sm U4 Ser T14 Lr Wb Wr Bc Cw HR.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (count_smallO o n) as Cs. fold m k in Cs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold k m in Sz,Tag.
 destruct (lin3xm8_core.lean_gap_left k (i0K k+(a-2)) t K Lr T14) as (Gl1 & Gl2). fold gl in Gl1,Gl2.
 apply (rt_open RT);[exact A4|exact Xa|exact N|]. fold k. intros d0 D0.
 destruct (lean_four (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t gl _ w cr d0 X1 Xf R0 R1 K Ser ltac:(lia) ltac:(lia) ltac:(lia) Sz (conj Lr Gl1) Gl2 Wb Wr Bc Cw D0)
   as (q & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold wordP,wordW. fold k m. replace (rt_w RT+u*(PK k+3)+t+PK k+(2*PK k+3)+5-(lin3h94_tail.tailSeedO o m+1)) with q by lia. exact M.
 - exact (Eq R _ HR).
Qed.

From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3xt6_core lin3xt6_route lin3b2_rle lin3d28_dd lin3d31_child lin3e0_fastphi lin3e105_skel lin3e108_l1 lin3e108_l1s lin3e111_int lin3e111_marg lin3e12_ret lin3e17_val lin3e20_zone lin3e331_unit lin3e35_kap lin3e707_cost lin3e707_token lin3e707_train lin3e709_body lin3e709_render lin3e709_stage lin3e709_walk lin3e714_reserve lin3e93_sweep lin3f10_body lin3f10_cycle lin3f10_guard lin3f10_stage lin3f13_dead lin3h96_walk lin3i03_meter lin3v21_tight.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require lin3f79_base lin3f11_walk.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3d28_dd lin3e12_ret lin3e17_val lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard lin3f10_body lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3e93_sweep.
Local Open Scope nat_scope.
From L3 Require Import lin3f11_walk.
From L3 Require lin3v21_three lin3e111_marg lin3f14_child lin3f14_frozen lin3v16_word lin3e51_sweepv lin3f79_base lin3e105_skel.
From L3 Require Import lin3e37_lean lin3e51_wakef lin3e708_shape lin3e213_train lin3e216_room lin3e223_place lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3e93_sweep.
Local Open Scope nat_scope.
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3v21_three.
From L3 Require lin3e105_skel lin3e111_marg lin3e17_law lin3e51_sweepv lin3e714_train lin3e757_bound lin3i08_pass lin3v09_head lin3v09_site lin3v16_word.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3d28_dd lin3e20_zone.
From L3 Require Import lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e223_place lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e92_crossz lin3e96_ind lin3e224_class lin3e787_stop lin3f01_tight lin3f01_trail lin3f01_enter lin3e699_guard lin3e699_pin lin3f01_site lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque trailIndex headFits measured.
From L3 Require Import lin3e478_moves lin3e331_unit lin3f01_tight lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e787_stop lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child lin3e731_render lin3e136_foldv lin3e51_wakef lin3v21_tight lin3v21_walk.
Local Open Scope nat_scope.
Local Transparent lin3f01_trail.headFits.
From L3 Require lin3xt6_core lin3xt6_route lin3xp0_three lin3xp0_site lin3xp0_read lin3v16_threes lin3f15_child lin3h94_tail lin3h94_fold lin3e706_single lin3e712_rest lin3e220_choice lin3e223_token lin3e91_chain lin3e699_guard.
From L3 Require Import lin3xt6_core lin3xt6_route.
From L3 Require Import lin3e220_choice lin3e223_token lin3e91_chain lin3e712_rest lin3e699_guard lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque previousGaps.
From L3 Require lin3e774_residue lin3e77_real lin3xu4_word lin3xb8_zeron lin3xd9_read.
From L3 Require Import lin3xd9_head lin3xd9_merge lin3xd9_step lin3xd9_word lin3xd9_tail lin3xd9_site lin3xd9_read lin3xt4_mtrail.
Local Open Scope nat_scope.
From L3 Require Import lin3xt4_mband lin3xt4_msite lin3xt4_mread.
Local Open Scope nat_scope.
(* lin3xt4_mroute: THE FULL-MERGE CrossTwo STOP OVER Route (site law + reading): from the pair site to the route's exit, every level index k >= 7, window mergeWide (4.78127 <= R <= 5).
   One theorem, three wrappers.  LINE: not an instance (Route true n); missing: finish_cross_mergedW / tail_two_mergedW at origin 1 (tailAtO true). *)
Theorem merged_stop_route n q (RT:Route false n) rear c :
 let m:=S n in let k:=level n in let h:=S (18+4*q) in let a:=trailIndex k h in let u:=turnsLeft m h in let t:=S (3+2*(q+2)) in
 7<=k -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 7<=u ->
 stopSpec k (20+8*(q+2)) (3+2*(q+2)) CrossTwo -> mergeWide k q -> lin3e787_pair.pairSite n q rear CrossTwo c ->
 exists dst R,c -[tm]->* dst /\ lin3h94_tail.tailAtO false n (Lres m (Fb1R m)) (S h) (a+2) t (L6K k) R dst /\
  forall Fb,rt_land RT Fb (S h) (a+2) t (L6K k) R (mergeP RT u t) (trailRuns (previousGaps k q) rear).
Proof.
 intros m k h a u t K7 Room Room2 U7 Test Bd Site.
 destruct (tail_two_mergedW n q rear c K7 Room Test Bd Site) as (dst & Run & Ts).
 destruct (merged_route n q RT rear dst K7 Room Room2 U7 Ts) as (R & At & Ld).
 exists dst,R. exact (conj Run (conj At Ld)).
Qed.
Definition merged_stop_pinch n q (M:level n mod 4=2) := merged_stop_route n q (route_pinch n M).
Definition merged_stop_fold n q (M:level n mod 4=3) := merged_stop_route n q (route_fold n M).
Definition merged_stop_child n q (K:7<=level n) (M:level n mod 4=0) := merged_stop_route n q (route_child n K M).

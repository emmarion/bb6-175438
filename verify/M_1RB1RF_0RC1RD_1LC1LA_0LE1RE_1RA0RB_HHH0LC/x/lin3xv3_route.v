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
From L3 Require lin3xu9_walk lin3xh4_ser lin3h05_origin lin3e787_stop lin3e227_relay lin3e707_token lin3e714_reserve lin3e105_skel lin3m2_ahalf lin3e709_walk lin3f11_walk.
From L3 Require Import lin3xv3_num.
From L3 Require lin3xv3_walk lin3f15_child lin3e51_wakef lin3f01_enter.
(* lin3xv3_route: THE READING BEHIND A CROSSFOUR CASCADE, ONCE OVER lin3xt6_route.Route, for every route with head digit 1 (pinch, fold, line).
   Behind the head v: dropped markers vs, a gap g, the shorter child's word, then the older word with a payable gap G0.  Exit olderP: KV, digit 1, residue 3, size olderW; the number of markers does not enter.
   Mentions the old base: margin (olderP). *)
Definition olderW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+4*PK (level n)+11+(if lin3e709_walk.lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1).
Definition olderP {o n} (RT:Route o n) u t (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) KV 1 (olderW RT u t) 3 e.
Theorem older_route o n (RT:Route o n) Fb h a t v vs g p rest G0 R Rr :
 let ka:=level n in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 rt_x RT=1 -> 4<=a -> firstIndex o h=i0K ka+a -> 2*h+4<=cntA (S n) o ->
 lin3f11_walk.seriesW ka v t (lin3h94_tail.tailSeedO o (S n)+1) u (trlO ka (i0K ka+(a-2)) t v [] (lin3h94_fold.finalPlanO o n h)) ->
 4<=u<=P0K ka -> 1<=t<=P0K ka -> lin3e707_token.broad ka v -> dropsRearR ka vs g p rest R (lin3f01_enter.olderRuns ka G0 Rr) ->
 lin3f15_child.rearPrice ka G0 -> lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))=3 ->
 rt_land RT Fb h a t v (trailRuns (vs++[g]) R) (olderP RT u t) Rr.
Proof.
 intros ka u X1 A4 Xa Hc Ser U4 T1 Bv (Pj & Pl & Bvs & Bg & Rg & HR & Wp) RP RN.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold ka in Sz.
 apply (rt_open RT);[exact A4|exact Xa|exact Hc|]. fold ka. rewrite X1. intros d0 D0.
 destruct (lin3xv3_walk.older_walk (rt_r RT) ka (rt_f RT) (rt_w RT) _ u t v vs p _ g rest G0 d0 Pj Pl R0 R1 K Ser U4 T1 ltac:(lia) Sz Bv Bvs Bg Rg Wp RP RN D0)
   as (w & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold olderP,olderW. fold ka.
   replace (rt_w RT+u*(PK ka+3)+t+4*PK ka+11+(if lin3e709_walk.lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1)) with w by lia. exact M.
 - exact (Eq R Rr HR).
Qed.

(* lin3ya8_z_xs8_wroute: lin3xs8_wroute over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e112_join lin3f02_site lin3f11_walk lin3f79_base.
From L3 Require lin3e105_skel.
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
From L3 Require Import lin3e478_moves lin3e331_unit lin3f01_tight lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3xs6_z_f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e787_stop lin3e700_space lin3f10_guard lin3xs6_z_f10_guard lin3i05_pinch lin3i05_unit lin3xs6_z_i05_unit lin3i05_res lin3e758_meter lin3xs6_z_e758_meter lin3i03_meter lin3e714_reserve lin3xs6_z_e714_reserve lin3f14_child lin3xs6_z_f14_child lin3e731_render lin3e136_foldv lin3e51_wakef lin3v21_tight lin3v21_walk lin3xs6_z_v21_walk.
From L3 Require lin3h94_tail lin3e706_single lin3e706_join.
From L3 Require Import lin3xt6_core lin3ya3_z_xt6_core lin3xt6_route lin3ya3_z_xt6_route lin3ya8_z_xt6_route lin3xs8_wcore lin3ya3_z_xs8_wcore.
From L3 Require Import lin3xs8_wroute lin3ya3_z_xs8_wroute.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits measured.
Local Open Scope nat_scope.
Local Transparent lin3f01_trail.headFits.
Local Open Scope nat_scope.
Theorem kid_entered n h a t g R Fb :
 let m:=S n in let k:=level n in let u:=lin3e705_end.turnsLeft m h in let b:=lastSide false u in
 7<=k -> k mod 4=0 -> 4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 lin3f11_walk.seriesW k g t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (lin3e706_single.finalPlan n h)) ->
 1<=t -> 4<=u -> 2*t+2*u<=cntA m false+2 -> (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 exists d w c obj len,
  lin3f79_base.StepOKL (lin3e112_join.scE m Fb) obj len d /\
  (if b then lin3xs6_z_e714_reserve.margin 18 (p4 (upperP k)) K1 1 w c d else lin3xs6_z_e714_reserve.margin 18 (p4 (upperP k)) KE 0 w c d) /\
  (c=lin3e105_skel.rN g \/ b=true /\ c=4+lin3e105_skel.rN g mod 2) /\
  w+2=PK k+4+u*(PK k+3)+t+(if b then 0 else 1) /\
  lin3e706_join.incoming m (tailSeed m+1) (trlG k g (lin3e706_single.finalPlan n h)) (lin3e706_single.rearRuns n h a t g R) 0inf=obj (den R 0inf).
Proof.
 intros m k u b K7 K4 A4 Xa N Ser T1 U4 Sm Pay Cap.
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (wide_route false n (route_kid n K7 Ev Lc) Fb h a t g R A4 Xa N T1 Sm U4 Ser Pay Cap) as L.
 destruct L as (e & obj & len & Step & (c & Cc & M) & Eq).
 change (lin3h94_tail.turnsLeftO false (S n) h) with u in Cc,M.
 change (lastSide (rt_f (route_kid n K7 Ev Lc)) u) with b in Cc,M.
 assert (Ts:lin3h94_tail.tailSeedO false (S n)=1) by (change (tailSeed (S n)=1);unfold tailSeed;rewrite Ev,Lc;reflexivity).
 exists e,(wideW (route_kid n K7 Ev Lc) u t b),c,obj,len. split;[exact Step|]. split;[destruct b;exact M|]. split;[exact Cc|]. split;[|exact Eq].
 unfold wideW. rewrite Ts. change (rt_w (route_kid n K7 Ev Lc)) with (PK (level n)+4). change (rt_x (route_kid n K7 Ev Lc)) with 0. fold k. destruct b;lia.
Qed.

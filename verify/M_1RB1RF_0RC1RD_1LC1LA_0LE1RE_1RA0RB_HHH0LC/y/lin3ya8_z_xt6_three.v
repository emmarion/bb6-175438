(* lin3ya8_z_xt6_three: lin3xt6_three over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3v21_three.
From L3 Require lin3e105_skel lin3v09_head.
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
From L3 Require lin3xp0_three lin3xp0_site lin3v16_threes lin3f15_child.
From L3 Require Import lin3xt6_core lin3ya3_z_xt6_core lin3xt6_route lin3ya3_z_xt6_route lin3ya8_z_xt6_route.
From L3 Require Import lin3e220_choice lin3e223_token lin3e91_chain lin3e712_rest lin3e699_guard lin3e787_stop.
From L3 Require Import lin3xt6_three lin3ya3_z_xt6_three.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits measured.
Local Open Scope nat_scope.
Local Transparent lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Opaque previousGaps.
Theorem three_route n (RT:Route false n) q Fb g cr R Rr :
 let m:=S n in let k:=level n in let t:=S (3+2*(q+2)) in
 let h:=18+4*q+2 in let a:=trailIndex k h in let u:=turnsLeft m h in
 let p:=2*PK k+3 in let gl:=lin3v21_three.leanGap k (i0K k+(a-2)) t g in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree ->
 headFits n h t \/ lin3v09_head.exactRoom k (i0K k+(a-2)) t g -> lin3v21_three.leanHead n h t -> 4<=u ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z -> lin3e105_skel.rN g=3 ->
 (p4 (P0K k)<=Z.of_N gl)%Z ->
 bchk p cr=true -> (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z ->
 den R 0inf=itemV (Bword (PK k) cr) (den Rr 0inf) ->
 rt_land RT Fb h a t g R (outP RT u t (lin3e105_skel.rN (cr-bneed p))) Rr.
Proof.
 intros m k t h a u p gl Room Room2 Stop Guard Lh U4 Pay Cap Res3 Lr Bc Cw HR.
 destruct (lin3xp0_three.three_series_strip n q g Room Room2 Stop Guard Lh Pay) as ((Ser & T14) & U1 & Sm & A4 & Xa & N).
 exact (lean_route false n RT Fb h a t g cr R Rr A4 Xa N ltac:(unfold t;clear;lia) Sm U4 Ser T14 Cap Res3 Lr Bc Cw HR).
Qed.
Theorem three_exit_route n (RT:Route false n) q rear h' a t g R Fb :
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in let h:=18+4*q+2 in let u:=turnsLeft m h in
 7<=k -> lastTurn k=q -> chooseStop k q=CrossThree ->
 lin3xp0_site.threeRoom n q -> lin3v21_three.leanHead n h (S d) ->
 (p4 (P0K k)<=Z.of_N (lin3v21_three.leanGap k (i0K k+(trailIndex k h-2)) (S d)
    (N.of_nat (countM k (firstIndex false (18+4*q)+2) (S (2+d))+3))))%Z ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 4<=u ->
 lin3f01_site.tailData n q rear CrossThree h' a t g R -> (L6K k<=g)%N ->
 h'=h /\ t=S d /\ rt_land RT Fb h' a t g R (outP RT u (S d) 3) (trailRuns (previousGaps k q) rear).
Proof.
 intros m k d h u K7 Last Stop Guard Lh Lr Room Room2 U4 TD Pay.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (lin3v16_threes.three_price n q s mm K7 Last Stop CD) as (Rg & Cg & Bc & Cr & Res).
 cbv zeta in Rg,Cg,Bc,Cr,Res. fold k in Rg,Cg,Bc,Cr,Res. fold d in Rg,Cg,Bc,Cr,Res,HR,Hg,Ht.
 set (j:=firstIndex false (18+4*q)) in *.
 set (w:=lowerGap k j d (bigToken s mm)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 replace (S (S (18+4*q))) with h in Hh by (unfold h;lia).
 subst h' t. split;[reflexivity|]. split;[reflexivity|].
 unfold lin3xp0_site.threeRoom in Guard. cbv zeta in Guard. fold k d j in Guard.
 replace (S (S (18+4*q))) with h in Guard by (unfold h;lia).
 rewrite <-Hg in Lr,Guard.
 change (S (2+d)) with (2+S d) in Hg. rewrite <-Hg in Rg,Cg.
 assert (HI:den R 0inf=itemV (Bword (PK k) (N.of_nat (residueM k (j+2) (2+S d) w))) (den O 0inf)).
 { rewrite HR. exact (lin3f15_child.older_item k _ O). }
 rewrite Ea.
 pose proof (three_route n RT q Fb g _ R O Room Room2 Stop Guard Lh U4 Pay Cg Rg Lr Bc Cr HI) as T.
 cbv zeta in T. fold k m in T. rewrite Res in T. exact T.
Qed.

(* lin3xs6_z_xp0_threes: lin3xp0_threes WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xp0_threes. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3xp0_site lin3xp0_three lin3xs6_z_xp0_three.
From L3 Require lin3b2_rle lin3e136_foldv lin3e137_cnt lin3e20_zone lin3e220_choice lin3e221_loop lin3e223_place lin3e223_token lin3e35_kap lin3e368_origin lin3e36_res lin3e456_mar lin3e699_guard lin3e700_space lin3e705_end lin3e712_rest lin3e731_render lin3e787_stop lin3e91_chain lin3e93_sweep lin3f01_enter lin3f01_site lin3f15_child lin3i03_meter lin3i05_law lin3i08_pass lin3xs6_z_i08_pass lin3r_rules lin3v04_pass lin3xs6_z_v04_pass lin3v09_site lin3v16_threes lin3xs6_z_v16_threes lin3v21_three lin3xs6_z_v21_three.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e712_rest lin3e137_cnt lin3e220_choice lin3e223_token lin3e223_place lin3e368_origin lin3e36_res lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3f01_enter lin3e699_guard lin3f01_site lin3e93_sweep.
From L3 Require Import lin3e705_end lin3f01_site lin3e136_foldv lin3e731_render lin3e699_guard lin3e712_rest lin3f15_child lin3e93_sweep.
From L3 Require Import lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3xs6_z_i08_pass lin3i03_meter lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3xs6_z_v04_pass lin3e93_sweep.
From L3 Require Import lin3xp0_threes.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque previousGaps.
Local Open Scope nat_scope.
Local Notation three_price := lin3v16_threes.three_price.
Theorem three_exit_strip n q rear src :
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in
 let h:=18+4*q+2 in let u:=turnsLeft m h in
 k mod 4=2 -> 7<=k -> lastTurn k=q -> chooseStop k q=CrossThree ->
 lin3xp0_site.threeRoom n q -> lin3v21_three.leanHead n h (S d) ->
 (p4 (P0K k)<=Z.of_N (lin3v21_three.leanGap k (i0K k+(trailIndex k h-2)) (S d)
    (N.of_nat (countM k (firstIndex false (18+4*q)+2) (S (2+d))+3))))%Z ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 4<=u ->
 tailSite n q rear CrossThree src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (mergedR (p4 (upperP k)) false (lin3e456_mar.sweep_size m+3*PK k+9+u*(PK k+3)+S d) 3)
   (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k d h u K4 K7 Last Stop Guard Lh Lr Room Room2 U4 (h' & a & t & g & R & TD & Pay & At).
 set (p:=2*PK k+3).
 destruct (lin3i05_law.two_left n K4) as (Ev & Two). fold m in Ev,Two.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (three_price n q s mm K7 Last Stop CD) as (Rg & Cg & Bc & Cr & Res).
 cbv zeta in Rg,Cg,Bc,Cr,Res. fold k in Rg,Cg,Bc,Cr,Res. fold d in Rg,Cg,Bc,Cr,Res,HR,Hg,Ht.
 set (j:=firstIndex false (18+4*q)) in *.
 set (w:=lowerGap k j d (bigToken s mm)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 replace (S (S (18+4*q))) with h in Hh by (unfold h;lia).
 subst h' t.
 unfold lin3xp0_site.threeRoom in Guard. cbv zeta in Guard. fold k d j in Guard.
 replace (S (S (18+4*q))) with h in Guard by (unfold h;lia).
 rewrite <-Hg in Lr,Guard.
 change (S (2+d)) with (2+S d) in Hg. rewrite <-Hg in Rg,Cg.
 assert (HI:den R 0inf=itemV (Bword (PK k) (N.of_nat (residueM k (j+2) (2+S d) w))) (den O 0inf)).
 { rewrite HR. exact (older_item k _ O). }
 rewrite Ea in At.
 pose proof (lin3xs6_z_xp0_three.three_pinch_strip n q (Fb1R m) g _ R O src Ev Two Room Room2 Stop Guard Lh U4 Pay Cg Rg Lr Bc Cr HI At) as T.
 cbv zeta in T. fold k m in T. fold p in Res. fold p in T. rewrite Res in T. exact T.
Qed.

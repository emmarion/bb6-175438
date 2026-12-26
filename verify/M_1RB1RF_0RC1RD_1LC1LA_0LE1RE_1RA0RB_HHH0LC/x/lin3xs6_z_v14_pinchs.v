(* lin3xs6_z_v14_pinchs: lin3v14_pinchs WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v14_pinchs. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e136_foldv lin3e137_cnt lin3e20_zone lin3e220_choice lin3e221_loop lin3e223_place lin3e223_token lin3e35_kap lin3e456_mar lin3e699_guard lin3e700_space lin3e705_end lin3e712_rest lin3e731_render lin3e787_site lin3e787_stop lin3e787_visit lin3e91_chain lin3e93_sweep lin3f01_enter lin3f01_site lin3f15_child lin3i03_meter lin3i05_law lin3i08_pass lin3xs6_z_i08_pass lin3r_rules lin3v04_band lin3v04_bsite lin3v04_pass lin3xs6_z_v04_pass lin3v06_coarse lin3v08_full lin3xs6_z_v08_full lin3v14_pinchw lin3xs6_z_v14_pinchw.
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
From L3 Require Import lin3e712_rest lin3e787_visit lin3e137_cnt lin3e220_choice lin3e223_token lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e787_site lin3e91_chain lin3e787_stop lin3f01_enter lin3e699_guard lin3f01_site lin3e93_sweep.
From L3 Require Import lin3e705_end lin3f01_site lin3e136_foldv lin3e731_render lin3e699_guard lin3e712_rest lin3f15_child lin3e93_sweep.
From L3 Require Import lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3xs6_z_i08_pass lin3i03_meter lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3xs6_z_v04_pass lin3e93_sweep.
From L3 Require Import lin3v14_pinchs.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque previousGaps.
Local Open Scope nat_scope.
Theorem pinch_full_exit n q rear src :
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in let i:=20+8*(q+2) in
 let h:=18+4*q+2 in let u:=turnsLeft m h in let b:=negb (Nat.even u) in
 k mod 4=2 -> 7<=k -> lastTurn k=q -> lin3v04_band.fullBand k q ->
 stopSpec k i (3+2*(q+2)) MergeTwo ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 4<=u ->
 tailSite n q rear MergeTwo src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (mergedR (p4 (upperP k)) b (lin3e456_mar.sweep_size m+3*PK k+9+u*(PK k+3)+S d) 3)
   (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k d i h u b K4 K7 Last B Test Room Room2 U4 (h' & a & t & g & R & TD & Pay & At).
 set (p:=2*PK k+3).
 pose proof Test as Test0. cbv beta iota zeta delta [stopSpec] in Test0.
 destruct Test0 as (_ & En & Bad). fold i d in En,Bad.
 destruct (lin3i05_law.two_left n K4) as (Ev & Two). fold m in Ev,Two.
 destruct (turn_facts n q Room) as (_ & J & _ & I0 & _). fold k in J,I0.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (lin3v08_full.merge_price n q s mm K7 Last B Test CD) as ((Rg & Cg & Bc & Cr) & Res).
 cbv zeta in Res. fold k in Rg,Cg,Bc,Cr,Res.
 rewrite J in HR,Hg,Rg,Cg,Bc,Cr,Res. fold i d in HR,Hg,Rg,Cg,Bc,Cr,Res.
 set (w:=lowerGap k i d (bigToken s mm)) in *.
 set (cr:=N.of_nat (residueM k (i+2) (2+S d) w)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 replace (S (S (18+4*q))) with h in Hh by (unfold h;lia).
 subst h' t. rewrite <-Hg in Rg,Cg.
 assert (HI:den R 0inf=itemV (Bword (PK k) cr) (den O 0inf)).
 { rewrite HR. unfold cr. rewrite <-older_item,older_runs. reflexivity. }
 rewrite Ea in At.
 pose proof (lin3xs6_z_v14_pinchw.merge_pinch_word n q (Fb1R m) g cr R O src Ev Two Room Room2 En Bad U4 Pay Cg Rg Bc Cr HI At) as T.
 cbv zeta in T. fold k m in T. fold p in Res. fold p in T. rewrite Res in T. exact T.
Qed.
Theorem pinch_full_band_pass n U src :
 let m:=S n in let k:=level n in let q:=lastTurn k in let d:=3+2*(q+2) in
 let u:=turnsLeft m (18+4*q+2) in let b:=negb (Nat.even u) in
 k mod 4=2 -> 7<=k -> lin3v04_band.fullBand k q -> 4<=u -> siteAt n U src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (mergedR (p4 (upperP k)) b (lin3e456_mar.sweep_size m+3*PK k+9+u*(PK k+3)+S d) 3)
   (den (trailRuns (previousGaps k q) (lastRear k U))) dst.
Proof.
 intros m k q d u b K4 K7 B U4 Site.
 destruct (lin3v04_bsite.site_merge_band n U src K7 B Site) as (mid & R1 & X).
 fold k q in X.
 pose proof Site as (_ & _ & Test & _). fold k q in Test.
 rewrite (lin3v04_band.full_stop _ _ B) in Test.
 destruct (lin3v06_coarse.coarse_turn n (k-7) ltac:(unfold k in *;lia)) as (_ & _ & Cnt).
 fold k q in Cnt.
 destruct (pinch_full_exit n q _ mid K4 K7 eq_refl B Test (room_to_cross n K7) Cnt U4 X) as (dst & R2 & M).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ R1 R2)|exact M].
Qed.

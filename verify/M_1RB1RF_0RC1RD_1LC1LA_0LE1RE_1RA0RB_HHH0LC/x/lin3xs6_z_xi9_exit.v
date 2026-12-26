(* lin3xs6_z_xi9_exit: lin3xi9_exit WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xi9_exit. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e136_foldv lin3e137_cnt lin3e17_law lin3e20_zone lin3e213_train lin3e216_room lin3e221_blocks lin3e221_full lin3e221_loop lin3e223_place lin3e35_kap lin3e37_lean lin3e456_mar lin3e51_wakef lin3e700_space lin3e705_end lin3e707_cost lin3e707_token lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e731_render lin3e93_sweep lin3e96_ind lin3f01_enter lin3f01_trail lin3f10_guard lin3xs6_z_f10_guard lin3i03_meter lin3i08_pass lin3xs6_z_i08_pass lin3i39_walk lin3xs6_z_i39_walk lin3r_rules lin3v04_frozen lin3xs6_z_v04_frozen lin3v04_pass lin3xs6_z_v04_pass lin3v07_zero lin3xs6_z_v07_zero lin3v07_marg lin3xs6_z_v07_marg lin3v07_mpass lin3v07_osite lin3i44_pass lin3xs6_z_i44_pass lin3e91_chain lin3e712_rest lin3e787_visit lin3f01_site lin3v08_site lin3i05_law lin3e77_real lin3xi9_word lin3xs6_z_xi9_word lin3xi9_met lin3xs6_z_xi9_met.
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
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e221_full lin3e223_place lin3e221_blocks lin3e35_kap lin3e700_space lin3e705_end lin3e96_ind lin3f01_trail lin3f01_enter lin3e93_sweep.
From L3 Require Import lin3e705_end lin3f01_trail lin3e707_train lin3f10_guard lin3xs6_z_f10_guard lin3e213_train lin3e216_room lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3i03_meter lin3i39_walk lin3xs6_z_i39_walk lin3e731_render lin3e136_foldv lin3e51_wakef lin3e17_law lin3v04_frozen lin3xs6_z_v04_frozen lin3e93_sweep.
From L3 Require Import lin3e91_chain lin3e712_rest lin3f01_site.
From L3 Require Import lin3xi9_exit.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque previousGaps.
Theorem pinch_short_exit n q rear (src:Q*tape) :
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in let i:=20+8*(q+2) in let h:=18+4*q+2 in let u:=turnsLeft m h in
 k mod 4=2 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> enables k (i+2) (S d) -> ~mergeOK k (i+2) (S d) -> 4<=u ->
 lin3v08_site.shortSiteX n q rear src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (margin 9 (p4 (upperP k)) K1 0 (lin3e456_mar.sweep_size m+3*PK k+(if Nat.even u then 10 else 9)+u*(PK k+3)+d) 3)
   (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k d i h u K4 Room Room2 En Bad U4 (g & rest & Rt & Pay & Rest & H & At & PrE & PrO & ResE & ResO).
 destruct (lin3i05_law.two_left n K4) as (Ev & Two). fold m in Ev,Two.
 fold k in Pay,Rest,H,At,PrE,PrO,ResE,ResO.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 replace (S (S (18+4*q))) with h in At by (unfold h;lia).
 set (p:=2*PK k+2) in *.
 assert (HI:den Rt 0inf=fzB p ([S0]^^rest *> den O 0inf)).
 { rewrite H. replace (2*PK k+3) with (S p) by (unfold p;lia). apply lin3e77_real.WOv_fzB. unfold p. lia. }
 destruct (lin3xs6_z_xi9_met.met_short_pinch n q (Fb1R m) g Rt src Ev Two Room Room2 En Bad U4 Pay (proj1 (proj2 PrO)) At)
   as (mid & qe & c & R1 & Sz & (Q64 & Qc) & Cf & Cc & En1).
 fold m k in Sz,Qc,Cf,Cc,En1. fold h in Sz,Qc,Cf,Cc,En1. fold u in Sz,Qc,Cf,Cc,En1.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 destruct (lin3xs6_z_xi9_word.short_entered _ m qe c (negb (Nat.even u)) g rest Rt O mid K Q64 ltac:(change (S m+2) with k;lia) Qc Cf Cc PrE PrO HI En1) as (dst & R2 & M).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ R1 R2)|].
 change (S m+2) with k in M. fold p in M.
 destruct (Nat.even u);cbn [negb] in M.
 - rewrite ResO in M. match goal with |- metAt _ _ (margin _ _ _ _ ?a _) _ _ => replace a with (qe+p+3) by (rewrite Sz;unfold p,d;lia) end. exact M.
 - rewrite ResE in M. match goal with |- metAt _ _ (margin _ _ _ _ ?a _) _ _ => replace a with (qe+p+2) by (rewrite Sz;unfold p,d;lia) end. exact M.
Qed.

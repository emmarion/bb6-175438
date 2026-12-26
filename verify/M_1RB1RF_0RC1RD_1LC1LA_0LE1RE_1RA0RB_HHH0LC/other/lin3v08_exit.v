From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_blocks lin3e221_full lin3e221_loop lin3e223_place lin3e35_kap lin3e395_band lin3e51_wakef lin3e699_guard lin3e700_space lin3e705_end lin3e712_rest lin3e714_reserve lin3e77_real lin3e787_site lin3e787_stop lin3e787_visit lin3e91_chain lin3e93_sweep lin3f01_enter lin3f01_site lin3h94_fold lin3i03_fold lin3i03_lead lin3i03_meter lin3i16_three lin3r_rules lin3v04_band lin3v06_coarse lin3v07_odd lin3v07_pass lin3v08_site.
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
From L3 Require Import lin3e712_rest lin3e787_visit lin3e137_cnt lin3e221_full lin3e223_place lin3e221_blocks lin3e35_kap lin3e700_space lin3e705_end lin3e787_site lin3e91_chain lin3e787_stop lin3f01_enter lin3e699_guard lin3f01_site lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e705_end lin3f01_site lin3e714_reserve lin3e77_real lin3e51_wakef lin3e699_guard lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque previousGaps.
From L3 Require Import lin3e20_zone lin3e223_place lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3h94_fold lin3i16_three lin3i03_meter lin3i03_lead lin3i03_fold lin3e51_wakef lin3f01_enter lin3e221_full lin3e93_sweep lin3e77_real lin3e714_reserve lin3v07_odd.
Local Open Scope nat_scope.
Local Notation shortSiteX := lin3v08_site.shortSiteX.
Definition shortSize k u d := if Nat.even u then 3*PK k+10+u*(PK k+3)+d else 3*PK k+11+u*(PK k+3)+d.
Theorem short_exit n q rear src :
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in let i:=20+8*(q+2) in
 let h:=18+4*q+2 in let u:=turnsLeft m h in
 k mod 4=3 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 enables k (i+2) (S d) -> ~mergeOK k (i+2) (S d) -> 4<=u ->
 shortSiteX n q rear src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (margin 9 (p4 (upperP k)) K1 0 (shortSize k u d) 3)
   (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k d i h u K4 Room Room2 En Bad U4 (g & rest & Rt & Pay & Rest & H & At & PrE & PrO & ResE & ResO).
 destruct (three_left n K4) as (Ev & One). fold m in Ev,One.
 destruct (turn_facts n q Room) as (_ & J & _ & I0 & _). fold k in J,I0.
 destruct (index_facts k (18+4*q) 2 I0) as (_ & A4 & Xa & _ & _).
 fold h in A4,Xa.
 fold k in Pay,Rest,H,At,PrE,PrO,ResE,ResO.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 replace (S (S (18+4*q))) with h in At by (unfold h;lia).
 set (a:=trailIndex k h) in *.
 set (p:=2*PK k+2) in *.
 assert (N0:2*h+4<=cntA m false) by (unfold h;lia).
 destruct (met_final_foldO false n (Fb1R m) h a (S (S d)) g Rt src Ev One Xa N0 At) as (c2 & R2 & F).
 destruct (met_pass_frontO false n (Fb1R m) h a (S (S d)) g Rt c2 Ev One F) as (mid & R3 & Fr).
 assert (HI:den Rt 0inf=fzB p ([S0]^^(N.to_nat (N.of_nat rest)) *> den O 0inf)).
 { rewrite H,Nat2N.id. replace (2*PK k+3) with (S p) by (unfold p;lia).
   apply WOv_fzB. unfold p. lia. }
 set (Qe:=fun e:sst=>margin 9 (p4 (upperP k)) K1 0 (shortSize k u d) 3 e).
 assert (St:forall s0,frontP m (Fb1R m) s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den (rearRunsO false n h a (S (S d)) g Rt) 0inf=ob (den O 0inf)).
 { intros s0 F0. unfold Qe,shortSize. destruct (Nat.even u) eqn:Ue.
   - destruct PrE as (Rg & Cg & Bc & Cr). fold p in Bc,Cr.
     pose proof (lin3v07_pass.short_trailS n q (Fb1R m) g (N.of_nat rest) Rt O Ev One Room Room2 En Bad U4 Ue Pay Cg Rg Bc Cr HI s0 F0) as T.
     cbv zeta in T. fold k in T. fold p in T. rewrite ResE in T. exact T.
   - destruct PrO as (Rg & Cg & Bc & Cr). fold p in Bc,Cr.
     pose proof (short_trailO n q (Fb1R m) g (N.of_nat rest) Rt O Ev One Room Room2 En Bad U4 Ue Pay Cg Rg Bc Cr HI s0 F0) as T.
     cbv zeta in T. fold k in T. fold p in T. rewrite ResO in T. exact T. }
 destruct (met_step _ m (frontP m (Fb1R m)) Qe _ (den O) mid St Fr) as (dst & R4 & Md).
 exists dst.
 split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|exact Md].
Qed.
Lemma turns_four n :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 k mod 4=3 -> 7<=k -> 4<=turnsLeft m (18+4*q+2).
Proof.
 intros m k q K4 K7.
 destruct (three_left n K4) as (_ & One). fold m in One.
 destruct (lin3v06_coarse.coarse_turn n (k-7) ltac:(unfold k in *;lia)) as (R4 & _ & _).
 fold k q m in R4.
 pose proof (Nat.pow_nonzero 4 (5+(k-7)) ltac:(lia)) as P0.
 unfold turnsLeft. rewrite One. apply Nat.div_le_lower_bound;lia.
Qed.
Theorem short_band_pass n U src :
 let m:=S n in let k:=level n in let q:=lastTurn k in let d:=3+2*(q+2) in
 let u:=turnsLeft m (18+4*q+2) in
 k mod 4=3 -> 7<=k -> lin3v04_band.shortBand k q -> siteAt n U src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (margin 9 (p4 (upperP k)) K1 0 (shortSize k u d) 3)
   (den (trailRuns (previousGaps k q) (lastRear k U))) dst.
Proof.
 intros m k q d u K4 K7 B Site.
 assert (U4:4<=u) by exact (turns_four n K4 K7).
 destruct (lin3v08_site.site_short_bandX n U src K7 B Site) as (mid & R1 & X).
 fold k q in X.
 pose proof Site as (_ & _ & Test & _). fold k q in Test.
 rewrite (lin3v04_band.short_stop _ _ B) in Test.
 cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & En & Bad).
 destruct (lin3v06_coarse.coarse_turn n (k-7) ltac:(unfold k in *;lia)) as (_ & _ & Cnt).
 fold k q in Cnt.
 destruct (short_exit n q _ mid K4 (room_to_cross n K7) Cnt En Bad U4 X) as (dst & R2 & M).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ R1 R2)|exact M].
Qed.

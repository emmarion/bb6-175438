From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e136_foldv lin3e137_cnt lin3e20_zone lin3e220_choice lin3e221_loop lin3e223_place lin3e223_token lin3e224_rear lin3e308_test lin3e35_kap lin3e368_origin lin3e395_band lin3e51_wakef lin3e699_guard lin3e700_space lin3e705_end lin3e712_rest lin3e731_render lin3e787_site lin3e787_stop lin3e787_visit lin3e91_chain lin3e92_inv lin3e93_sweep lin3f01_enter lin3f01_site lin3f15_child lin3f16_gates lin3f16_price lin3h94_fold lin3i03_fold lin3i03_lead lin3i03_meter lin3i16_three lin3r_rules lin3v04_band lin3v04_bsite lin3v04_gain lin3v04_mpass lin3v04_pass lin3v06_coarse lin3v08_bill lin3v08_exit.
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
From L3 Require Import lin3e712_rest lin3e787_visit lin3e137_cnt lin3e220_choice lin3e223_token lin3e223_place lin3e224_rear lin3e308_test lin3e368_origin lin3e92_inv lin3e35_kap lin3e700_space lin3e705_end lin3e787_site lin3e91_chain lin3e787_stop lin3f01_enter lin3e699_guard lin3f01_site lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e705_end lin3f01_site lin3e136_foldv lin3e731_render lin3e51_wakef lin3e699_guard lin3e712_rest lin3f15_child lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque previousGaps.
From L3 Require Import lin3e20_zone lin3e223_place lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3h94_fold lin3i16_three lin3i03_meter lin3i03_lead lin3i03_fold lin3e731_render lin3e136_foldv lin3e51_wakef lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation mergePrice := lin3v04_mpass.mergePrice.
Theorem merge_price n q s mm :
 let k:=level n in
 7<=k -> lastTurn k=q -> lin3v04_band.fullBand k q ->
 stopSpec k (20+8*(q+2)) (3+2*(q+2)) MergeTwo ->
 carryData k (20+8*q+8) (S (S (3+2*q))) s mm ->
 mergePrice n q s mm /\
 (let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
  let cr:=N.of_nat (residueM k (j+2) (2+S d) (lowerGap k j d (bigToken s mm))) in
  lin3e105_skel.rN (cr-bneed (2*PK k+3))=3).
Proof.
 intros k K7 Last B Test CD.
 assert (K:3<=k) by lia.
 pose proof (room_to_cross n K7) as Room. fold k in Room. rewrite Last in Room.
 destruct (turn_facts n q Room) as (_ & J & E & _). fold k in J,E.
 pose proof (lin3f16_gates.previous_gates k q K7 Last (proj1 Room)) as G.
 destruct (lin3f16_price.carried_token k _ _ s mm K G CD) as (T & T3).
 pose proof (four_valid _ _ _ E) as V.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (One & Two & _).
 pose proof (lin3v04_band.full_deficit k K7) as Def. cbv zeta in Def. rewrite Last in Def.
 specialize (Def B).
 set (j:=firstIndex false (18+4*q)) in *. set (d:=3+2*(q+2)) in *.
 assert (V2:valOKh k (j+2) (2+S d)) by (apply V;lia).
 destruct (lin3v04_gain.gain_res k (j+2) (S d) K V2 (proj2 Two)) as (G3 & _ & GU).
 destruct (lin3v08_bill.full_price k j d (bigToken s mm) K T T3 One Two V2 Def) as (Bc & Cr & Res).
 split;[|exact Res]. unfold mergePrice. cbv zeta. fold k j d.
 exact (conj G3 (conj (GU Def) (conj Bc Cr))).
Qed.
Theorem full_exit n q rear src :
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in let i:=20+8*(q+2) in
 let h:=18+4*q+2 in let u:=turnsLeft m h in let b:=Nat.even u in
 k mod 4=3 -> 7<=k -> lastTurn k=q -> lin3v04_band.fullBand k q ->
 stopSpec k i (3+2*(q+2)) MergeTwo ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 4<=u ->
 tailSite n q rear MergeTwo src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (mergedR (p4 (upperP k)) b (3*PK k+10+u*(PK k+3)+S d) 3)
   (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k d i h u b K4 K7 Last B Test Room Room2 U4 (h' & a & t & g & R & TD & Pay & At).
 set (p:=2*PK k+3).
 pose proof Test as Test0. cbv beta iota zeta delta [stopSpec] in Test0.
 destruct Test0 as (_ & En & Bad). fold i d in En,Bad.
 destruct (three_left n K4) as (Ev & One). fold m in Ev,One.
 destruct (turn_facts n q Room) as (_ & J & _ & I0 & _). fold k in J,I0.
 destruct (index_facts k (18+4*q) 2 I0) as (_ & A4 & Xa & _ & _).
 fold h in A4,Xa.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (merge_price n q s mm K7 Last B Test CD) as ((Rg & Cg & Bc & Cr) & Res).
 cbv zeta in Res. fold k in Rg,Cg,Bc,Cr,Res.
 rewrite J in HR,Hg,Rg,Cg,Bc,Cr,Res. fold i d in HR,Hg,Rg,Cg,Bc,Cr,Res.
 set (w:=lowerGap k i d (bigToken s mm)) in *.
 set (cr:=N.of_nat (residueM k (i+2) (2+S d) w)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 replace (S (S (18+4*q))) with h in Hh by (unfold h;lia).
 subst h' t. rewrite <-Hg in Rg,Cg.
 assert (N0:2*h+4<=cntA m false) by (unfold h;lia).
 rewrite <-Ea in Xa.
 destruct (met_final_foldO false n (Fb1R m) h a (S d) g R src Ev One Xa N0 At) as (c2 & R2 & F).
 destruct (met_pass_frontO false n (Fb1R m) h a (S d) g R c2 Ev One F) as (mid & R3 & Fr).
 assert (HI:den R 0inf=itemV (Bword (PK k) cr) (den O 0inf)).
 { rewrite HR. unfold cr. rewrite <-older_item,older_runs. reflexivity. }
 set (Qe:=fun e:sst=>mergedR (p4 (upperP k)) b (3*PK k+10+u*(PK k+3)+S d) 3 e).
 assert (St:forall s0,frontP m (Fb1R m) s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den (rearRunsO false n h a (S d) g R) 0inf=ob (den O 0inf)).
 { intros s0 F0. rewrite Ea. unfold Qe.
   pose proof (merge_trailS n q (Fb1R m) g cr R O Ev One Room Room2 En Bad U4 Pay Cg Rg Bc Cr HI s0 F0) as T.
   cbv zeta in T. fold k in T. fold p in Res. fold p in T. rewrite Res in T. exact T. }
 destruct (met_step _ m (frontP m (Fb1R m)) Qe _ (den O) mid St Fr) as (dst & R4 & Md).
 exists dst.
 split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|exact Md].
Qed.
Theorem full_band_pass n U src :
 let m:=S n in let k:=level n in let q:=lastTurn k in let d:=3+2*(q+2) in
 let u:=turnsLeft m (18+4*q+2) in let b:=Nat.even u in
 k mod 4=3 -> 7<=k -> lin3v04_band.fullBand k q -> siteAt n U src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (mergedR (p4 (upperP k)) b (3*PK k+10+u*(PK k+3)+S d) 3)
   (den (trailRuns (previousGaps k q) (lastRear k U))) dst.
Proof.
 intros m k q d u b K4 K7 B Site.
 destruct (lin3v04_bsite.site_merge_band n U src K7 B Site) as (mid & R1 & X).
 fold k q in X.
 pose proof Site as (_ & _ & Test & _). fold k q in Test.
 rewrite (lin3v04_band.full_stop _ _ B) in Test.
 destruct (lin3v06_coarse.coarse_turn n (k-7) ltac:(unfold k in *;lia)) as (_ & _ & Cnt).
 fold k q in Cnt.
 destruct (full_exit n q _ mid K4 K7 eq_refl B Test (room_to_cross n K7) Cnt
   (lin3v08_exit.turns_four n K4 K7) X) as (dst & R2 & M).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ R1 R2)|exact M].
Qed.

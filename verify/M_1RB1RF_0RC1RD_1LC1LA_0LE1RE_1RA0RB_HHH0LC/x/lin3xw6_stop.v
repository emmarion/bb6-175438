From BusyCoq Require Individual62 TM.
From L3 Require lin3xp0_site lin3xp0_three.
From L3 Require lin3b2_rle lin3e136_foldv lin3e137_cnt lin3e20_zone lin3e220_choice lin3e221_loop lin3e223_place lin3e223_token lin3e35_kap lin3e368_origin lin3e36_res lin3e456_mar lin3e699_guard lin3e700_space lin3e705_end lin3e712_rest lin3e731_render lin3e787_stop lin3e91_chain lin3e93_sweep lin3f01_enter lin3f01_site lin3f15_child lin3i03_meter lin3i05_law lin3i08_pass lin3r_rules lin3v04_pass lin3v09_site lin3v16_threes lin3v21_three.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e705_end lin3f01_site lin3e136_foldv lin3e731_render lin3e699_guard lin3e712_rest lin3f15_child lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque previousGaps.
From L3 Require Import lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep.
Local Open Scope nat_scope.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e72_ind lin3e787_stop lin3e83_law lin3e91_chain lin3e93_sweep lin3f01_guard lin3f01_site lin3f27_link lin3h97_link lin3i03_front lin3i03_meter lin3i08_pass lin3i08_root lin3i18_cap lin3i47_metfront lin3r_rules lin3v04_band lin3v04_pass lin3v05_end lin3v05_step lin3v06_coarse lin3v08_exit lin3v08_fold lin3v08_size lin3v09_site lin3v14_cross lin3v14_face lin3v14_pinchs lin3v14_twin lin3v15_faceg lin3v15_last lin3v15_turn lin3v16_cthree lin3v16_four lin3v16_modes lin3v21_cthree lin3v21_four lin3w23_marker lin3w24_room lin3w26_lean lin3w48_c_w16_fold lin3w48_c_w20_pinch30 lin3w48_c_w23_pinch1 lin3w48_c_w24_fold lin3x05_last lin3x05_merge lin3x05_pass lin3x05_site lin3y03_num.
From L3 Require lin3xp0_stop lin3xn0_fold lin3xq9_fold lin3e36_res lin3f01_enter lin3ex4_pass lin3w48_c_w16_fold lin3xp0_site lin3xp0_read lin3v21_cthree lin3v15_turn lin3e715_saved.
From L3 Require lin3xt6_core lin3xt6_route lin3xt6_three lin3xp0_three lin3xp0_threes lin3xp0_read lin3xp0_stop lin3xq9_fold lin3xq9_stop lin3i47_metfront lin3v04_pass lin3i08_pass lin3e395_band lin3e456_mar lin3xn0_fold lin3v21_cthree.
From L3 Require Import lin3xt6_core lin3xt6_route lin3xt6_three.
Local Notation uT := lin3v08_fold.uT.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Open Scope nat_scope.
Local Transparent upperP.
From L3 Require Import lin3xt6_reg lin3xu6_route lin3xu6_exit.
From L3 Require lin3xs4_stop lin3xm8_room lin3xm8_site lin3xm8_facts lin3v14_cross lin3v16_four lin3v21_four lin3w24_room lin3i08_root lin3i03_front lin3ex4_pass lin3e227_relay lin3e787_stop lin3w48_c_w24_fold lin3v09_site.
Local Notation onePass := lin3xs4_stop.onePass.
Local Notation readR := lin3ex4_pass.readR.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation sizeP := lin3ex4_pass.sizeP.
From L3 Require Import lin3xu6_reg.
From L3 Require lin3w48_c_w16_fold lin3xv3_num lin3xv3_site lin3xv3_route lin3xv3_cross lin3xu9_two lin3w60_step lin3w23_marker lin3e705_gate lin3h94_tail lin3h96_series lin3w03_size lin3w11_size lin3e224_class.
From L3 Require Import lin3e37_lean lin3e83_law lin3e705_end lin3f01_enter lin3e96_ind lin3e137_cnt lin3e368_origin lin3e92_inv lin3e36_res lin3e221_loop lin3f01_site lin3e223_place.
From L3 Require lin3i05_unit lin3xv3_lsite lin3xv3_lread lin3xv3_lopen lin3xv3_lwin lin3xv3_lwalk lin3xw6_chain lin3xw6_site lin3xw6_read lin3xv8_fstep lin3xv8_fall lin3e17_val lin3e709_body lin3e24_law lin3e105_skel lin3xe0_trail lin3w48_c_w24_fold lin3v16_four lin3i47_metfront lin3v04_pass lin3e451_pairs.
(* lin3xw6_stop: THE STOP PART OF A NESTED LATE CROSSFOUR OF ANY NESTING DEPTH m (the window lin3xw6_chain.nestW k e0 es t, m = length es), pinch and fold,
   above 60/13 (lin3xv8_fstop with m a variable; m = 0 is the late stop of lin3xv3, m = 1 the stop of lin3xv8).
   chain_reading: one proof for any opening (meter M, start side f, start size w0); exit front F1 with the SIZE OF THE LEAN CROSSFOUR STOP.
   chain_pinch, chain_fold: StopOK.  Mentions the old base through lin3xw6_read (margin) only. *)
Local Notation nestW := lin3xw6_chain.nestW.
Local Open Scope nat_scope.
Theorem chain_reading n e0 es (M:N->Z) (f:bool) w0 :
 let m:=S n in let k:=level n in let q:=lastTurn k in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 let qq:=w0+turnsLeft m (21+4*q)*(PK k+3)+S (S d)+3*PK k+8-(tailSeed m+1) in
 7<=k -> 64<=w0<=3*PK k+20 -> tailSeed m<=7 ->
 (forall h a objs R (Q:sst->Prop) Rr,4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
   (forall d0,lin3f10_stage.phase_r 8 k f w0 d0 -> exists obj len e,StepM d0 obj len e /\ Q e /\ den (lin3e108_l1s.runsL k objs R) 0inf=obj (den Rr 0inf)) ->
   forall src,lin3e108_l1s.TrL k (a+2*turnsLeft m h) (tailSeed m+1) (L6K k) objs R (lin3e451_pairs.residual k (a+2*turnsLeft m h) (leftCount m) (Lres m (Fb1R m))) src ->
   exists dst,src -[tm]->+ dst /\ metAt (M (Fb1R m)) m Q (den Rr) dst) ->
 chooseStop k q=lin3e787_stop.CrossFour -> (60*(1021*256*1021*lin3e699_pin.measured k q)<13*2^lin3e83_law.pK k)%Z -> nestW k e0 es (tokJ k (j+6) (S (S d)+2)) ->
 qq+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q<=lin3e714_train.limit (upperP k) ->
 onePass n (M (Fb1R m)) lin3f27_link.F1 qq.
Proof.
 intros m k q j d qq K7 W0 Sd Op Stop Lo Win Lim.
 unfold onePass. cbv zeta. fold k q. intros rear c (_ & Site). fold k q in Site. rewrite Stop in Site. cbn [lin3e787_site.selected] in Site.
 set (T0:=tokJ k (j+6) (S (S d)+2)) in *. set (df:=lin3xv3_lwin.dfOf k T0).
 set (mm:=length es).
 pose proof (lin3xw6_chain.chain_len k (e0::es) (PK k) (PK k-1) df Win ltac:(discriminate)) as Cl. cbn [length] in Cl. fold mm in Cl.
 assert (Wf:expOK (j+6) (S (S d)+2) -> lin3xw6_chain.headOK k T0 (firstn (S mm) (lin3e17_val.dtsN (PK k))) (lin3xw6_chain.chainBs (PK k) (PK k-1) df (e0::es)) (lin3xw6_chain.chainLf (PK k-1) (e0::es)) (lin3xw6_chain.chainG (PK k) df (e0::es))).
 { intro Ex. destruct (lin3xw6_chain.nestW_fall k (j+6) (S (S d)+2) e0 es K7 ltac:(lia) Ex Win) as (b0 & bs & Eb & Fo). fold T0 df in Eb,Fo. rewrite Eb. exact (proj1 Fo). }
 destruct (lin3xw6_site.tail_four_fall mm _ _ _ n q rear c K7 eq_refl Stop Lo ltac:(fold k;lia) Wf Site) as (c1 & cr & w & R0 & RP & RN & Gs & End & Ser & A4 & X & Ei & Ex6).
 cbv zeta in End,Ser,A4,X,Ei,Ex6. fold k j d in End,Ser,A4,X,Ei,Ex6.
 set (h:=S (S (S (18+4*q)))) in *. set (a:=trailIndex k h) in *.
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold k q m in Cnt.
 assert (N:2*h+4<=cntA m false) by (unfold h;lia).
 set (gs:=previousGaps k q) in *. set (Rr:=trailRuns gs rear) in *.
 destruct (lin3xw6_chain.nestW_fall k (j+6) (S (S d)+2) e0 es K7 ltac:(lia) Ex6 Win) as (b0 & bs & EB & _ & FB & B0 & Rs & L1 & Lp1 & Lb & (G1 & G2) & Gr & Mb).
 fold T0 df mm in EB,FB,B0,Rs,L1,Lp1,Lb,G1,G2,Gr,Mb.
 set (T:=T0) in *.
 pose proof (lin3w48_c_w24_fold.turns_four3 n (k-7) ltac:(fold k;lia)) as U4. unfold lin3v16_four.uFour in U4. fold m k q in U4.
 replace (18+4*q+3) with (21+4*q) in U4 by lia.
 assert (Eh:h=21+4*q) by (unfold h;lia).
 pose proof (lin3h96_series.count_smallO false n) as Cs. fold k m in Cs.
 destruct (turns_spec m h N) as (_ & Tl).
 assert (Ub:turnsLeft m h<=P0K k) by (clear -Tl Cs;lia).
 assert (Nb:S (S d)<=P0K k) by (unfold d,h in *;clear -Cs N;lia).
 rewrite <-Eh in U4. assert (Eu:turnsLeft m h=turnsLeft m (21+4*q)) by (rewrite Eh;reflexivity).
 set (u:=turnsLeft m h) in *.
 assert (Go:forall d0,lin3f10_stage.phase_r 8 k f w0 d0 -> exists obj len e,StepM d0 obj len e /\
   lin3v04_pass.mergedR (p4 (upperP (S m+2))) false qq 3 e /\
   den (lin3e108_l1s.runsL k (lin3xe0_trail.lateObjs n h a (S (S d))) (lin3xv8_fstep.fallObjE k T (lin3xw6_chain.chainBs (PK k) (PK k-1) df (e0::es)) (lin3xw6_chain.chainLf (PK k-1) (e0::es)) (lin3xw6_chain.chainG (PK k) df (e0::es)) [] (lin3xw6_site.shortTrainN k (S mm) w (olderRuns k cr Rr)))) 0inf=obj (den Rr 0inf)).
 { intros d0 D0.
   rewrite EB.
   destruct (lin3xw6_read.nest_four_readM mm k f w0 (S (S d)) (tailSeed m+1) u _ T b0 bs _ _ w cr Rr d0 K7 ltac:(lia) Ser (conj U4 Ub) Nb W0
     FB B0 Rs L1 Lp1 Lb Mb (conj G1 G2) Gr Gs RP RN D0) as (obj & len & e & qx & St & Qx & Mg & Eq).
   exists obj,len,e. split;[exact St|]. split;[|exact Eq].
   unfold lin3v04_pass.mergedR. change (S m+2) with k. replace qq with qx by (unfold qq;rewrite <-Eu;lia). exact Mg. }
 destruct (Op h a _ _ _ Rr A4 X N Go c1 End) as (mid & Run & Mt).
 destruct (lin3e715_saved.saved_gaps k q K7) as (Len & Tg). cbv zeta in Len. fold gs in Len,Tg.
 pose proof (proj1 (lin3e707_token.large_scale k ltac:(lia))) as Big.
 assert (P0:128<=upperP (S m+2)) by (change (S m+2) with k;unfold upperP,Pnx,PK;lia).
 assert (Q64:64<=qq) by (unfold qq;lia).
 unfold lin3v04_pass.mergedR in Mt.
 change (upperP k) with (upperP (S m+2)) in Tg,Lim |- *.
 rewrite <-Len in Lim |- *.
 destruct (lin3i47_metfront.met_entered_any _ m true qq 3 _ _ mid P0 Tg Q64 ltac:(clear -Lim;lia) (or_introl eq_refl) Mt) as (dst & R1 & At1).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ R0 (progress_evstep_trans _ _ _ _ Run R1))|exact At1].
Qed.
Section Parts.
Variables (n0 z e0:nat) (es:list nat).
Let n := S n0.
Let k := level n.
Let q := lastTurn k.
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Stop : chooseStop k q=lin3e787_stop.CrossFour.
Hypothesis Lo : (60*(1021*256*1021*lin3e699_pin.measured k q)<13*2^lin3e83_law.pK k)%Z.
Hypothesis Win : nestW k e0 es (tokJ k (firstIndex false (18+4*q)+6) (S (S (3+2*(q+2)))+2)).
Lemma n4 : 4<=n. Proof. clear -Kz Z1. unfold k,level in Kz. lia. Qed.
Theorem chain_pinch : k mod 4=2 -> StopOK n z (S q).
Proof.
 intro M2. pose proof (lin3ex4_pass.cap_pinch n0 z M2 n4) as Cap. fold n in Cap.
 pose proof (lin3ex4_pass.sweep_le n n4) as Sw. fold k in Sw.
 assert (Sz:sizeP n z (mP n) lin3f27_link.F1 (lin3v16_four.qeFourP n) (18+4*q+3)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 3 (lin3e456_mar.sweep_size (S n)+4*PK k+11) 9);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v16_four.qeFourP,lin3v16_four.uFour;cbv zeta;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 destruct (lin3i05_law.two_left n M2) as (Ev & Two).
 assert (Rm:lin3v16_four.qeFourP n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 assert (Ts:tailSeed (S n)=3) by (unfold tailSeed;rewrite Ev,Two;reflexivity).
 pose proof (lin3i05_unit.pinch_size (S n)) as Pz. change (S (S n)+2) with k in Pz.
 destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _).
 pose proof (chain_reading n e0 es (fun Fb=>lin3i08_pass.startMeter (S n) Fb) true (lin3e456_mar.sweep_size (S n)+PK k+7)) as P. cbv zeta in P. fold k q in P.
 replace (lin3e456_mar.sweep_size (S n)+PK k+7+turnsLeft (S n) (21+4*q)*(PK k+3)+S (S (3+2*(q+2)))+3*PK k+8-(tailSeed (S n)+1)) with (lin3v16_four.qeFourP n) in P
  by (unfold lin3v16_four.qeFourP,lin3v16_four.uFour;cbv zeta;fold k q;rewrite Ts;replace (18+4*q+3) with (21+4*q) by lia;lia).
 assert (Ok:onePass n (mP n) lin3f27_link.F1 (lin3v16_four.qeFourP n)).
 { apply P;[lia|unfold PK in *;lia|lia| |exact Stop|exact Lo|exact Win|lia].
   intros h a objs R Q Rr A4 X N Go src St. exact (lin3xv3_lopen.pinch_open_any n (Fb1R (S n)) h a objs R Q Rr Ev Two A4 X N Go src St). }
 do 4 eexists. split;[left;split;[reflexivity|exact Ok]|exact Sz].
Qed.
Theorem chain_fold : k mod 4=3 -> StopOK n z (S q).
Proof.
 intro M3. pose proof (lin3ex4_pass.cap_fold n0 z M3 n4) as Cap. fold n in Cap.
 assert (Sz:sizeP n z (mF n) lin3f27_link.F1 (lin3v16_four.qeFourF n) (18+4*q+3)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 3 (4*PK k+12) 9);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v16_four.qeFourF,lin3v16_four.uFour;cbv zeta;fold k q;clear;lia. }
 destruct (lin3i16_three.three_left n M3) as (Ev & One).
 assert (Rm:lin3v16_four.qeFourF n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 assert (Ts:tailSeed (S n)=2) by (unfold tailSeed;rewrite Ev,One;reflexivity).
 destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _).
 pose proof (chain_reading n e0 es (fun Fb=>lin3e395_band.initial_width (S n) Fb) false (PK k+7)) as P. cbv zeta in P. fold k q in P.
 replace (PK k+7+turnsLeft (S n) (21+4*q)*(PK k+3)+S (S (3+2*(q+2)))+3*PK k+8-(tailSeed (S n)+1)) with (lin3v16_four.qeFourF n) in P
  by (unfold lin3v16_four.qeFourF,lin3v16_four.uFour;cbv zeta;fold k q;rewrite Ts;replace (18+4*q+3) with (21+4*q) by lia;lia).
 assert (Ok:onePass n (mF n) lin3f27_link.F1 (lin3v16_four.qeFourF n)).
 { apply P;[lia|unfold PK in *;lia|lia| |exact Stop|exact Lo|exact Win|lia].
   intros h a objs R Q Rr A4 X N Go src St. exact (lin3xv3_lopen.fold_open_any n (Fb1R (S n)) h a objs R Q Rr Ev One X N Go src St). }
 do 4 eexists. split;[left;split;[reflexivity|exact Ok]|exact Sz].
Qed.
End Parts.

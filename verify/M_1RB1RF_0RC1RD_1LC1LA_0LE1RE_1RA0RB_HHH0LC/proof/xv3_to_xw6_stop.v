(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 d28_to_d44_partial d44_to_e24_end_p1 e101_to_e121_lev e105_to_e107_skel e105_to_e707_train e111_to_e612_bound
 e123_to_e707_start e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e200_to_i39_walk e202_to_i05_turn
 e20_to_ex5_tie e213_to_e220_choice e227_to_e335_child e232_to_e493_land e259_to_i38_budget e27_to_xv8_fall e331_pack_to_pack e33_to_e115_p10
 e395_to_e761_measure e448_to_f23_slots e450_to_xi2_site e451_to_e451_guard e457_to_i08_pass e477_to_f03_head e491_to_e706_join e499_to_e512_hit
 e51_to_e93_frz e56_to_e57_ev e687_to_x04_spent e708_to_e709_stage e708_to_x04_series e714_to_x04_gap e72_to_e76_stop e734_to_x03_tape
 e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e758_to_i03_fold e774_to_xf2_cut e786_to_v10_fold e79_to_e455_front e82_to_e456_cap
 e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range e92_to_e509_factor ex4_to_xv5_root ex6u_to_xb1_scan f11_to_f80_f12_child
 f14_to_v07_marg f14_to_v16_word f15_to_w59_price f17_to_h93_rows h94_to_x28_fser i02_to_v14_face i04_to_v06_grow i05_to_w59_pinchs i12_to_w12_guards
 i47_to_v14_pinchs v04_band_to_bsite v14_to_v15_turn v16_foldg_to_modes v16_to_xt6_lser v18_to_w43_level v20_to_xm9_room v21_cthree_to_cthree
 w22_to_xh1_guard w26_to_xt4_ohead w41_to_xt7_root w60_to_xp0_stop x48_to_xt6_reg xd9_to_xv3_route xe0_to_xw6b_land xi2_to_xt2_prod xm8_to_xu6_exit
 xp0_to_xt6_three xq3_to_ya4_car3 xu9_to_xw6_site xv3_to_ya5_walk xw6_read_to_read.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xv3_lopen.
(* The openings of pinch and fold for a trail with any objects. A late head is not a trail object, so lin3xt6_route.rt_open, stated on tailAtO, does not
   take it.
   pinch_open_any, fold_open_any: from the trail to the register in front of it, with the objects and the right side as variables and the closing gap 6
   LpN PK. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv
 lin3e83_law lin3e35_kap lin3e92_crossz lin3e96_ind lin3e224_class lin3f01_enter lin3e699_guard lin3e699_pin lin3e478_moves lin3e331_unit
 lin3f01_tight lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place
 lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site
 lin3e787_stop lin3e700_space lin3f10_guard lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child lin3e731_render
 lin3e136_foldv lin3e51_wakef lin3v21_tight lin3v21_walk lin3xt6_core lin3e452_place lin3e453_spec lin3e453_join lin3e455_front lin3e477_index
 lin3e477_pair lin3e706_shape lin3i05_pinch.
Local Opaque trailIndex measured.
Theorem pinch_open_any n Fb h a objs R (Q:sst->Prop) Rr : let k:=level n in let m:=S n in
 Nat.even m=false -> leftCount m=2 -> 4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 (forall d0,phaseX 8 k 1 true (sweep_size m+PK k+7) d0 -> exists obj len e,StepM d0 obj len e /\ Q e /\ den (runsL k objs R) 0inf=obj (den Rr 0inf)) ->
 forall src,TrL k (a+2*turnsLeft m h) (tailSeed m+1) (L6K k) objs R (lin3e451_pairs.residual k (a+2*turnsLeft m h) (leftCount m) (Lres m Fb)) src ->
 exists dst,src -[tm]->+ dst /\ metAt (lin3i08_pass.startMeter m Fb) m Q (den Rr) dst.
Proof.
 intros k m Ev Two A4 Xa N Go src Start.
 destruct (pair_index n h a A4 Xa N Two) as (Ea & N5 & Li). fold m k in Ea,N5,Li.
 rewrite Ea,Two in Start. unfold tailSeed in Start. rewrite Ev,Two in Start.
 change (2*2-1+1) with 4 in Start.
 pose proof (last_pair_split m false) as (Z & _). cbv zeta in Z. rewrite Ev in Z.
 replace (m+3) with k in Z by (unfold k,level,m;lia). rewrite <-Li in Z.
 destruct (zero_to_pinch m Fb (nnL m-1) 4 (L6K k) (runsL k objs R) src
   ltac:(lia) ltac:(lia)) as (mid0 & P0 & TZ).
 - unfold expOK. lia.
 - replace (nnL m-1-2) with (nnL m-3) by lia. exact Z.
 - exact Start.
 - assert (O:Nat.odd m=true) by (unfold Nat.odd;rewrite Ev;reflexivity).
   destruct (sweep_zero m Fb (nnL m-1) 4 _ _ mid0 O TZ) as (gz & Gz & Sw).
   replace (nnL m-1-2) with (nnL m-3) in Gz,Sw by lia. change (S m+2) with k in Gz,Sw.
   pose proof (residue_one m Fb) as Res.
   assert (K:3<=k) by (unfold k,level;lia).
   destruct Sw as (W0 & G0 & n0 & Rp0 & Span & Run0).
   rewrite Li in Gz.
   pose proof (gap_broad m gz Ev) as Gb. cbv zeta in Gb.
   replace (m+3) with k in Gb by (unfold m,k,level;(clear;lia)). specialize (Gb Gz).
   destruct (pair_cap m Ev Two) as (X5 & T5). change (S m+2) with k in X5,T5.
   set (i:=i0K k+(nnL m-3)) in *.
   assert (R8:rOK 8) by (unfold rOK;lia).
   pose proof (snugR_mono 5 8 k KV 1 _ 1 _ ltac:(lia) (swept_start m Fb O Res)) as D0.
   pose proof (pinch_size m) as Sz. change (S m+2) with k in Sz.
   set (q0:=sweep_size m) in *.
   destruct (large_scale k K) as (Big & B1 & B2).
   assert (PKe:PK k=2*P0K k+2) by reflexivity.
   assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
   { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. clear - k;lia. }
   destruct (first_unit 8 k q0 (sweptC m Fb) (N.of_nat gz) R8 K ltac:(lia) ltac:(lia) D0 Gb) as (d1 & E1 & F1).
   destruct (marks_read 8 k i (q0+PK k+2) _ d1 R8 K X5 T5 ltac:(clear - Big N5 PKe Sz k m q0;lia) ltac:(clear - Big Cl N5 PKe Sz k m q0;lia) F1) as (d2 & V2 & F2).
   destruct (Go d2) as (obj & len & e & Step & Qe & Eq).
   { cbn [phaseX]. replace (q0+PK k+7) with (q0+PK k+2+5) by lia. exact F2. }
   pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E1:StepM _ (lin3e51_sweepv.objsV [lastA k gz]) _ _)
     (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V2) Step)) as [Run Cost].
   destruct (Run _ _ Rp0 (Lpin m) n0 (den Rr 0inf)) as (W' & G' & t' & Rp' & X & EqM).
   cbv beta in X.
   rewrite <-!markers,<-Eq in X.
   rewrite <-(read_full k i 4 (L6K k) _ K X5),<-as_A in X.
   exists (cfgS e W' (Lpin m) t' ([S0]^^(N.to_nat G') *> den Rr 0inf)).
   split;[exact (progress_trans _ _ _ _ P0 (progress_evstep_trans _ _ _ _ Run0 X))|].
   exists e,W',G',t'. split;[exact Qe|]. split;[exact Rp'|]. split;[reflexivity|].
   refine (meter_move _ _ _ _ _ _ _ _ _ _ _ (Cost (ex_intro _ W0 (ex_intro _ G0 Rp0))) EqM).
   unfold meter,lin3e757_bound.span,lin3i08_pass.startMeter,m. unfold m in Span. rewrite Span. lia.
Qed.
Theorem fold_open_any n Fb h a objs R (Q:sst->Prop) Rr : let k:=level n in let m:=S n in
 Nat.even m=true -> leftCount m=1 -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 (forall d0,phaseX 8 k 1 false (PK k+7) d0 -> exists obj len e,StepM d0 obj len e /\ Q e /\ den (runsL k objs R) 0inf=obj (den Rr 0inf)) ->
 forall src,TrL k (a+2*turnsLeft m h) (tailSeed m+1) (L6K k) objs R (lin3e451_pairs.residual k (a+2*turnsLeft m h) (leftCount m) (Lres m Fb)) src ->
 exists dst,src -[tm]->+ dst /\ metAt (lin3e395_band.initial_width m Fb) m Q (den Rr) dst.
Proof.
 intros k m Ev One Xa N Go src Start.
 destruct (lin3xe0_read.met_final_late n Fb h a objs R src Ev One Xa N Start) as (c2 & R2 & F).
 destruct (lin3xe0_read.met_front_late n Fb _ c2 Ev One F) as (mid & R3 & Fr).
 assert (St:forall s0,lin3i03_lead.frontP m Fb s0 -> exists ob len e,StepM s0 ob len e /\ Q e /\ den (runsL k objs R) 0inf=ob (den Rr 0inf)).
 { intros s0 [_ D0]. destruct (Go s0) as (obj & len & e & Step & Qe & Eq);[exact (snug_r _ _ _ _ _ _ D0)|]. exists obj,len,e. exact (conj Step (conj Qe Eq)). }
 destruct (met_step _ m (lin3i03_lead.frontP m Fb) Q _ (den Rr) mid St Fr) as (dst & R4 & Md).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|exact Md].
Qed.
End lin3xv3_lopen.

Module lin3xw6_stop.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e137_cnt lin3e223_token lin3e368_origin lin3e36_res lin3e35_kap lin3e91_chain lin3e699_guard
 lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter
 lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep lin3xt6_core lin3xt6_route lin3xt6_reg
 lin3xu6_exit.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation onePass := lin3xs4_stop.onePass.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured previousGaps.
Local Transparent upperP.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
(* The stop part of a nested late CrossFour of any nesting depth m (the window lin3xw6_chain.nestW k e0 es t, m = length es), pinch and fold,
   above 60/13.
   chain_reading: one proof for any opening (meter M, start side f, start size w0); exit front F1 with the size of the lean CrossFour stop.
   chain_pinch, chain_fold: StopOK. *)
Import lin3xu6_reg lin3e37_lean lin3e83_law lin3e96_ind lin3e92_inv lin3e36_res lin3e221_loop.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation sizeP := lin3ex4_pass.sizeP.
Local Notation nestW := lin3xw6_chain.nestW.
Theorem chain_reading n e0 es (M:N->Z) (f:bool) w0 :
 let m:=S n in let k:=level n in let q:=lastTurn k in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 let qq:=w0+turnsLeft m (21+4*q)*(PK k+3)+S (S d)+3*PK k+8-(tailSeed m+1) in
 6<=k -> 64<=w0<=3*PK k+20 -> tailSeed m<=7 ->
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
 destruct (lin3xw6_chain.nestW_fall k (j+6) (S (S d)+2) e0 es K7 ltac:(clear - d;lia) Ex6 Win) as (b0 & bs & EB & _ & FB & B0 & Rs & L1 & Lp1 & Lb & (G1 & G2) & Gr & Mb).
 fold T0 df mm in EB,FB,B0,Rs,L1,Lp1,Lb,G1,G2,Gr,Mb.
 set (T:=T0) in *.
 pose proof (lin3w24_fold.turns_four36 n (k-6) ltac:(fold k;(clear - A4 K7 Sd W0 a d k m q;lia))) as U4. unfold lin3v16_four.uFour in U4. fold m k q in U4.
 replace (18+4*q+3) with (21+4*q) in U4 by lia.
 assert (Eh:h=21+4*q) by (unfold h;(clear - q;lia)).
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
   destruct (lin3xw6_read.nest_four_readM mm k f w0 (S (S d)) (tailSeed m+1) u _ T b0 bs _ _ w cr Rr d0 K7 ltac:(clear - Sd m;lia) Ser (conj U4 Ub) Nb W0
     FB B0 Rs L1 Lp1 Lb Mb (conj G1 G2) Gr Gs RP RN D0) as (obj & len & e & qx & St & Qx & Mg & Eq).
   exists obj,len,e. split;[exact St|]. split;[|exact Eq].
   unfold lin3v04_pass.mergedR. change (S m+2) with k. replace qq with qx by (unfold qq;rewrite <-Eu;(clear - A4 Eu Qx Sd U4 W0 a d k m q u;lia)). exact Mg. }
 destruct (Op h a _ _ _ Rr A4 X N Go c1 End) as (mid & Run & Mt).
 destruct (lin3e715_saved.saved_gaps k q K7) as (Len & Tg). cbv zeta in Len. fold gs in Len,Tg.
 pose proof (proj1 (lin3e707_token.large_scale k ltac:(clear - K7 k;lia))) as Big.
 assert (P0:128<=upperP (S m+2)) by (change (S m+2) with k;unfold upperP,Pnx,PK;(clear - A4 Big a k;lia)).
 assert (Q64:64<=qq) by (unfold qq;(clear - A4 Big Cl Eu L1 Lb Sd U4 W0 a d k m mm q u;lia)).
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
Hypothesis Z1 : 0<=z.
Hypothesis Stop : chooseStop k q=lin3e787_stop.CrossFour.
Hypothesis Lo : (60*(1021*256*1021*lin3e699_pin.measured k q)<13*2^lin3e83_law.pK k)%Z.
Hypothesis Win : nestW k e0 es (tokJ k (firstIndex false (18+4*q)+6) (S (S (3+2*(q+2)))+2)).
Lemma n4 : 3<=n. Proof. clear -Kz Z1. unfold k,level in Kz. lia. Qed.
Theorem chain_pinch : k mod 4=2 -> StopOK n z (S q).
Proof.
 intro M2. pose proof (lin3ex4_pass.cap_pinch n0 z M2 n4) as Cap. fold n in Cap.
 pose proof (lin3ex4_pass.sweep_le n n4) as Sw. fold k in Sw.
 assert (Sz:sizeP n z (mP n) lin3f27_link.F1 (lin3v16_four.qeFourP n) (18+4*q+3)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 3 (lin3e456_mar.sweep_size (S n)+4*PK k+11) 9);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v16_four.qeFourP,lin3v16_four.uFour;cbv zeta;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 destruct (lin3i05_law.two_left n M2) as (Ev & Two).
 assert (Rm:lin3v16_four.qeFourP n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 assert (Ts:tailSeed (S n)=3) by (unfold tailSeed;rewrite Ev,Two;reflexivity).
 pose proof (lin3i05_unit.pinch_size (S n)) as Pz. change (S (S n)+2) with k in Pz.
 destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _).
 pose proof (chain_reading n e0 es (fun Fb=>lin3i08_pass.startMeter (S n) Fb) true (lin3e456_mar.sweep_size (S n)+PK k+7)) as P. cbv zeta in P. fold k q in P.
 replace (lin3e456_mar.sweep_size (S n)+PK k+7+turnsLeft (S n) (21+4*q)*(PK k+3)+S (S (3+2*(q+2)))+3*PK k+8-(tailSeed (S n)+1)) with (lin3v16_four.qeFourP n) in P
  by (unfold lin3v16_four.qeFourP,lin3v16_four.uFour;cbv zeta;fold k q;rewrite Ts;replace (18+4*q+3) with (21+4*q) by lia;lia).
 assert (Ok:onePass n (mP n) lin3f27_link.F1 (lin3v16_four.qeFourP n)).
 { apply P;[(clear - Kz Z1 k;lia)|unfold PK in *;(clear - Big Pz k n;lia)|(clear - Ts n;lia)| |exact Stop|exact Lo|exact Win|(clear - Rm k n q;lia)].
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
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 assert (Ts:tailSeed (S n)=2) by (unfold tailSeed;rewrite Ev,One;reflexivity).
 destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _).
 pose proof (chain_reading n e0 es (fun Fb=>lin3e395_band.initial_width (S n) Fb) false (PK k+7)) as P. cbv zeta in P. fold k q in P.
 replace (PK k+7+turnsLeft (S n) (21+4*q)*(PK k+3)+S (S (3+2*(q+2)))+3*PK k+8-(tailSeed (S n)+1)) with (lin3v16_four.qeFourF n) in P
  by (unfold lin3v16_four.qeFourF,lin3v16_four.uFour;cbv zeta;fold k q;rewrite Ts;replace (18+4*q+3) with (21+4*q) by (clear - q;lia);(clear - Ts k n q;lia)).
 assert (Ok:onePass n (mF n) lin3f27_link.F1 (lin3v16_four.qeFourF n)).
 { apply P;[(clear - Kz Z1 k;lia)|unfold PK in *;(clear - Big k;lia)|(clear - Ts n;lia)| |exact Stop|exact Lo|exact Win|(clear - Rm k n q;lia)].
   intros h a objs R Q Rr A4 X N Go src St. exact (lin3xv3_lopen.fold_open_any n (Fb1R (S n)) h a objs R Q Rr Ev One X N Go src St). }
 do 4 eexists. split;[left;split;[reflexivity|exact Ok]|exact Sz].
Qed.
End Parts.
End lin3xw6_stop.

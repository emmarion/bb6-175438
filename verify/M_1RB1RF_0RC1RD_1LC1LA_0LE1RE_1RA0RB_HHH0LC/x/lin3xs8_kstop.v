From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e108_l1s lin3e112_join lin3e137_cnt lin3e20_zone lin3e213_train lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e331_unit lin3e35_kap lin3e37_lean lin3e504_hist lin3e659_bound lin3e663_drift lin3e663_rate lin3e669_origin lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e705_gate lin3e706_join lin3e706_single lin3e707_token lin3e709_walk lin3e710_exact lin3e712_rest lin3e714_reserve lin3e714_train lin3e715_saved lin3e716_iter lin3e716_rear lin3e718_law lin3e719_rewind lin3e91_chain lin3e93_sweep lin3ex4_osite lin3f02_last lin3f02_site lin3f10_guard lin3f16_older lin3f17_row lin3f79_base lin3f80_f17_row lin3i06_rear lin3i47_put lin3r_rules lin3v19_hbot lin3w37_stop lin3w41_band lin3w41_series lin3w48_c_w32_wide lin3x04_pass lin3x05_child lin3x05_guard lin3x05_one lin3x05_site.
From L3 Require lin3xf5_read lin3xf5_mark lin3e695_base lin3e696_law lin3f18_sweep lin3v06_grow lin3xe9_read lin3f26_generic lin3e719_rewind lin3e259_index lin3w23_marker lin3xe9_pass lin3x92_scan lin3x92_cap lin3x04_seed lin3h95_scale lin3i08_join lin3i49_form lin3e669_origin lin3e725_tag lin3e717_paid lin3e594_prefix lin3e718_object lin3e41_tow lin3e573_order lin3e227_upper lin3e27_geo lin3i20_start lin3e699_pin lin3e83_law lin3f56_lean lin3e96_ind lin3x05_site lin3x05_one lin3x05_child lin3x05_guard lin3ex4_ostop lin3ex4_osite lin3b2_rle lin3e137_cnt lin3e20_zone lin3e213_train lin3e221_loop lin3e223_place lin3e257_measured lin3e331_unit lin3e35_kap lin3e504_hist lin3e659_bound lin3e671_law lin3e696_law lin3e699_guard lin3e700_space lin3e705_end lin3e705_gate lin3e707_token lin3e709_walk lin3e710_exact lin3e712_rest lin3e714_reserve lin3e714_train lin3e715_saved lin3e716_iter lin3e716_rear lin3e787_seed lin3e787_visit lin3e91_chain lin3e93_sweep lin3f02_last lin3f02_site lin3f10_guard lin3f16_older lin3f17_row lin3f18_sweep lin3f79_base lin3f80_f17_row lin3i06_rear lin3i47_put lin3v19_hbot lin3w37_seed lin3w37_stop lin3w41_band lin3w41_series lin3w41_site lin3x04_pass.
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
From L3 Require Import lin3e671_law lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e699_guard lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3e331_unit lin3f02_site lin3e112_join lin3f10_guard lin3e714_reserve lin3e213_train lin3e659_bound lin3e716_iter lin3e719_rewind lin3e504_hist lin3e714_train lin3e707_token lin3f16_older lin3f17_row lin3e716_rear lin3e715_saved lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3f16_older lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3f17_row lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Local Open Scope nat_scope.
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
From L3 Require Import lin3v19_hbot lin3x04_pass.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation due := lin3e504_hist.due.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Notation tailRel := (list run->nat->nat->nat->N->list run->Prop).
From L3 Require Import lin3e37_lean lin3e96_ind lin3h96_series lin3e41_tow lin3e573_order.
Local Open Scope nat_scope.
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e573_order.valueAt lin3e227_upper.tollL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation dP := lin3e41_tow.dP.
From L3 Require lin3xs8_wroute lin3xs8_band lin3xs8_series lin3xs8_fee lin3xs8_stop lin3xs4_stop lin3e787_visit lin3x05_site lin3e787_site.
(* lin3xs8_kstop (work/lin3xs8/gen_kid.py from lin3xf5_child.v): CHILD STOP, full MergeFour merge (75/11 < R <= 160), marker 0 gone at S q, over a free root (childStopX) and an occupied root (childStopOX).
   The pass is lin3xs8_wroute.kid_entered, i.e. the route-generic law at route_kid.  Not a statement that the machine never halts. *)
Lemma site_free n U c : lin3e787_site.siteAt n U c -> lin3xs4_stop.siteR n (lin3e787_visit.lastRear (level n) U) c.
Proof. intros (_ & _ & S). exact S. Qed.
Lemma site_occ n U c : lin3x05_site.occSite n U c -> lin3xs4_stop.siteR n (lin3x05_site.occRear (level n) U) c.
Proof. intros (_ & S). exact S. Qed.
Section Child.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (due k 0).
Local Notation P := (upperP k).
Hypothesis Ek : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis W : lin3xs8_band.fullFour k q.
Hypothesis Ap : (lin3e9_unit.AP P<valueAt d r (S q) 0)%Z.
Hypothesis Rm : 2*(18+4*q)+12<=cntA (S n) false.
Hypothesis U4 : 4<=turnsLeft (S n) (tailPairs q).
Hypothesis Cq : C<q.
Hypothesis Big : 2*(8*k+64)<=C.
Lemma K7c : 7<=k. Proof. clear - Ek. lia. Qed.
Lemma goneC : wideMarker d r (S q)=0.
Proof. apply lin3x92_cap.marker_gone. rewrite (lin3i08_join.root_scale k). exact Ap. Qed.
Lemma gapsC : previousGaps k (S q)=[].
Proof.
 destruct (lin3e715_saved.saved_gaps k (S q) K7c) as (Len & _). cbv zeta in Len. rewrite goneC in Len.
 destruct (previousGaps k (S q));[reflexivity|cbn in Len;clear - Len;lia].
Qed.

Theorem child_rear u m base Fb g : (L6K k<=g)%N -> (Z.of_N g<=64*p4 P)%Z -> C<=u -> u<q -> m<=P0K k -> lin3e719_rewind.sweepable k u m (S (q-u)) ->
 exists e y obj len,
  lin3f79_base.StepOKL (scE (S n) Fb) obj len e /\ rowAt 19 P false y 3 e /\
  turnsLeft (S n) (18+4*q)*(PK k+3)+S (q-u)*(P+3)+(PK k+4)<=y /\
  y<=turnsLeft (S n) (18+4*q)*(PK k+3)+S (q-u)*(P+3)+(PK k+4)+3+2*P0K k /\
  incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n (tailPairs q))) (rearRuns n (tailPairs q) (tailBase k q) (tailWait q) g
   (trailRuns (previousGaps k (S q)) (putRear d r (S q) (wideMarker d r q) (rearAfter d r u m (S (q-u)) base)))) 0inf=obj (den base 0inf).
Proof.
 intros Pay Cap Root Lt Mb Sw. pose proof K7c as K7.
 destruct (lin3w37_stop.four_turns n Rm) as (E4 & Qs). rewrite E4.
 destruct (lin3xs8_series.full_series n q g (room_to_cross n K7) Rm (lin3xs8_band.chooses_full k q K7 W) Pay) as (Ser & T1 & Sm & _ & A4 & Xa & N0).
 rewrite gapsC.
 destruct (lin3xs8_wroute.kid_entered n (tailPairs q) (tailBase k q) (tailWait q) g
   (trailRuns [] (putRear d r (S q) (wideMarker d r q) (rearAfter d r u m (S (q-u)) base))) Fb K7 K4 A4 Xa N0 Ser T1 U4 Sm Pay Cap)
   as (e0 & w & c & o1 & l1 & Run & Mg & Cc & Sz & I).
 set (v:=turnsLeft (S n) (tailPairs q)) in *. set (P1:=upperP k) in *. set (b:=lastSide false v) in *.
 pose proof (turns_small n (tailPairs q)) as U1. fold v in U1.
 destruct (lin3e707_token.large_scale k ltac:(clear - K7;lia)) as (Bg & _).
 pose proof (lin3w23_marker.last_marker k K7 P64) as Lq.
 destruct (lin3xe9_pass.last_rows k K7 Cq) as (_ & _ & _ & _ & _ & Di).
 set (L:=wideMarker d r q) in *.
 pose proof (lin3v06_grow.wide_le d r q) as Oc. fold L in Oc.
 assert (Q2:q/2<=q) by (apply Nat.Div0.div_le_upper_bound;lia).
 assert (EK:PK k=2*P0K k+2) by reflexivity.
 assert (EP:P1=4*PK k+8) by (change P1 with (Pnx (PK k));unfold Pnx;clear;lia).
 assert (EL:limit P1=(4*P1+16)*(4*P1+16)) by (unfold limit;apply Nat.pow_2_r).
 pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
 assert (Tq:S (S (q-u))<=P0K k+1) by (clear - Lt Qs;lia).
 pose proof (Nat.mul_le_mono_r _ _ (P1+3) Tq) as M2. rewrite (Nat.mul_succ_l (S (q-u))) in M2.
 assert (Sq:P0K k*(PK k+3)=2*(P0K k*P0K k)+5*P0K k) by (rewrite EK;ring).
 assert (Sq2:(P0K k+1)*(P1+3)=8*(P0K k*P0K k)+27*P0K k+19) by (rewrite EP,EK;ring).
 assert (Sq3:(4*P1+16)*(4*P1+16)=1024*(P0K k*P0K k)+5*(1024*P0K k)+80*80) by (rewrite EP,EK;ring).
 rewrite Sq in M1. rewrite Sq2 in M2. rewrite Sq3 in EL.
 assert (Mu4:4*(PK k+3)<=v*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Tw:tailWait q=2*q+9) by (unfold lin3e705_gate.tailWait;clear;lia). rewrite Tw in Sz.
 assert (P128:128<=P1) by (rewrite EP,EK;clear - Bg;lia).
 assert (Lq2:L<=q) by (clear - Oc Q2;lia).
 pose proof (lin3i08_join.root_scale k) as Ed. fold P1 in Ed.
 pose proof (lin3xf5_mark.last_two k K7 P64 ltac:(clear - Cq Big;lia)) as Lq1. fold L in Lq1.
 pose proof (lin3h95_scale.root_lean d r k C K7 eq_refl eq_refl eq_refl (lin3i49_form.plain_root k K7) (proj2 (lin3e669_origin.bottom_ready k K7)) Big) as Four.
 destruct Four as (Cl & _ & Mid0 & Lean0).
 pose proof (lin3xs8_fee.fee_cap6 k K7 P64 ltac:(pose proof W as W1;unfold lin3xs8_band.fullFour in W1;cbv zeta in W1;clear - W1;lia)) as Fc.
 pose proof (lin3i49_form.plain_root k K7) as Pr.
 assert (Q64:64<=w) by (clear - Sz Mu4 EK Bg;destruct b;lia).
 assert (Lim:w+P1+4+L<=limit P1) by (rewrite EL,EP;clear -Sz M1 Lq2 Qs EK;destruct b;lia).
 assert (Fee:(tollL (dP d)<=valueAt d r (S q) 0)%Z -> lin3e717_paid.endBounds (dP d) (w+dP d+1) (Z.to_N (valueAt d r (S q) 0-tollL (dP d)))).
 { intro Toll0. apply (lin3x92_scan.zero_fee d r C (S q) _ Pr Cl ltac:(clear - Cq;lia) ltac:(clear;lia));[rewrite Ed;clear - Lim;lia|exact goneC|exact Toll0|rewrite Ed;exact Fc]. }
 assert (M19:rowAt 19 (dP d) b w c e0).
 { rewrite Ed. pose proof (big_price P1 P128) as Y64. unfold rowAt.
   destruct b;exact (lin3i06_rear.margin_mono 18 19 (p4 P1) _ _ _ _ _ ltac:(lia) ltac:(pose proof (four_pos P1);lia) Mg). }
 destruct (lin3xf5_read.gone_zeroL d r C 19 b (S q) L w c e0 ltac:(clear;lia) ltac:(rewrite Ed;exact P128) (lin3e695_base.root_lined k K7) Mid0 Lean0 ltac:(clear - Cq;lia) goneC Lq1
   (lin3e725_tag.emitted_tags d r q Pr) Di Q64 ltac:(rewrite Ed;exact Lim) ltac:(rewrite Ed;exact Ap) Fee M19) as (o2 & l2 & e1 & Run2 & Rw1 & I2).
 rewrite Ed in Rw1.
 assert (Es:savedCount d r u m (S (q-u))=L) by (cbn [savedCount];replace (u+(q-u)) with q by (clear - Lt;lia);reflexivity).
 destruct (lin3f80_f17_row.rewind_c 19 k u m (S (q-u)) ltac:(clear;lia) K7 Root Sw false (w+P1+3+L+(if b then 1 else 0)) e1
   ltac:(clear -Q64;lia)
   ltac:(rewrite Es;fold P1;rewrite EL;clear -Sz M1 M2 Mb Lq2 Qs EK EP;destruct b;lia) Rw1)
   as (o3 & l3 & e & y & Path & Rw & Y & I3).
 rewrite Es in Y. fold P1 in Rw,Y,I3.
 exists e,y. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Path))|].
 split;[exact Rw|].
 split;[rewrite Nat.mul_add_distr_r;clear -Y Sz EP;destruct b;lia|].
 split;[rewrite Nat.mul_add_distr_r;clear -Y Sz Mb Qs EP;destruct b;lia|].
 rewrite I. cbn [trailRuns]. rewrite I2,I3. reflexivity.
Qed.
Theorem full_kid_stop : lin3e696_law.rootCase k C -> lin3f18_sweep.seedGap k -> lin3w37_stop.childStopX n (lin3w37_stop.wideTail n) (18+4*q) (PK k+4).
Proof.
 intros Choice Gap. unfold lin3w37_stop.childStopX. cbv zeta.
 intros U h a t g R Fb u m base Seed TD Pay. unfold lin3w37_stop.wideTail in TD. cbv zeta in TD.
 destruct TD as (-> & -> & -> & Cap & ->).
 destruct (lin3x04_seed.seed_sweep_pos k U u m base K7c (lin3w23_marker.last_marker k K7c P64) Choice Gap Seed) as (Root & Lt & Mb & Sw).
 split;[exact Root|]. split;[exact Lt|].
 unfold lin3e787_visit.lastRear. rewrite Seed. exact (child_rear u m base Fb g Pay Cap Root Lt Mb Sw).
Qed.
Theorem full_kid_site : lin3w37_stop.siteLawX n (lin3w37_stop.wideTail n).
Proof.
 intros U c Site. pose proof K7c as K7.
 destruct (lin3xe9_pass.last_rows k K7 Cq) as (In & Te & M & Fit & Fo & Di).
 destruct (lin3xs8_stop.full_siteR n (lin3e787_visit.lastRear k U) c K7 W Rm (site_free n U c Site) In Te M Fit Fo Di) as (mid & Run & Pay & At).
 destruct (lin3f02_site.four_single n K4) as (E & One).
 destruct (lin3xs8_series.full_series n q (lin3e710_exact.externalGap k q) (room_to_cross n K7) Rm (lin3xs8_band.chooses_full k q K7 W) Pay) as (_ & _ & _ & _ & _ & X & N).
 destruct (lin3f02_last.tail_child n (Fb1R (S n)) _ _ _ _ _ mid E One X N At) as (dst & Pg & F).
 exists dst. split;[exact (progress_trans _ _ _ _ Run Pg)|].
 do 5 eexists. split;[|exact (conj Pay F)].
 unfold lin3w37_stop.wideTail. cbv zeta.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact (lin3xs8_band.fullcap k q ltac:(clear - K7;lia) (lin3xs8_band.chooses_full k q K7 W))|reflexivity].
Qed.
(* the same over an occupied root *)
Theorem full_occ_stop : C mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lowD k 3)))%Z -> lin3x05_child.occGap k -> lin3ex4_ostop.childStopOX n (lin3ex4_ostop.occTail n) (18+4*q) (PK k+4).
Proof.
 intros Odd Ca Gap. unfold lin3ex4_ostop.childStopOX. cbv zeta.
 intros U h a t g R Fb TD Pay. unfold lin3ex4_ostop.occTail in TD. cbv zeta in TD.
 destruct TD as (-> & -> & -> & Cap & ->). pose proof K7c as K7.
 pose proof (lin3w23_marker.last_marker k K7 P64) as Lq.
 destruct (lin3x05_child.occ_sweep k K7 Lq Odd Ca Gap) as (Lt & Mb & Sw).
 exact (child_rear (S C) (lin3e259_index.markerAt 2 (S C)) (lin3x05_one.occBottom k U) Fb g Pay Cap (Nat.le_succ_diag_r _) Lt Mb Sw).
Qed.
Theorem full_occ_site : lin3ex4_ostop.siteLawOX n (lin3ex4_ostop.occTail n).
Proof.
 intros U c Site. pose proof K7c as K7.
 destruct (lin3xe9_pass.last_rows k K7 Cq) as (In & Te & M & Fit & Fo & Di).
 destruct (lin3xs8_stop.full_siteR n (lin3x05_site.occRear k U) c K7 W Rm (site_occ n U c Site) In Te M Fit Fo Di) as (mid & Run & Pay & At).
 destruct (lin3f02_site.four_single n K4) as (E & One).
 destruct (lin3xs8_series.full_series n q (lin3e710_exact.externalGap k q) (room_to_cross n K7) Rm (lin3xs8_band.chooses_full k q K7 W) Pay) as (_ & _ & _ & _ & _ & X & N).
 destruct (lin3f02_last.tail_child n (Fb1R (S n)) _ _ _ _ _ mid E One X N At) as (dst & Pg & F).
 exists dst. split;[exact (progress_trans _ _ _ _ Run Pg)|].
 do 5 eexists. split;[|exact (conj Pay F)].
 unfold lin3ex4_ostop.occTail. cbv zeta.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact (lin3xs8_band.fullcap k q ltac:(clear - K7;lia) (lin3xs8_band.chooses_full k q K7 W))|reflexivity].
Qed.
End Child.

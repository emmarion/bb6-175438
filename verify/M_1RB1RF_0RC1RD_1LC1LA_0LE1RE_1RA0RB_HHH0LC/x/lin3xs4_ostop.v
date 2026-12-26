From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ex4_ostop lin3xe9_pass lin3xe9_child lin3b2_rle lin3e108_l1s lin3e112_join lin3e137_cnt lin3e20_zone lin3e213_train lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e331_unit lin3e35_kap lin3e37_lean lin3e504_hist lin3e659_bound lin3e663_drift lin3e663_rate lin3e669_origin lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e705_gate lin3e706_join lin3e706_single lin3e707_token lin3e709_walk lin3e710_exact lin3e712_rest lin3e714_reserve lin3e714_train lin3e715_saved lin3e716_iter lin3e716_rear lin3e718_law lin3e719_rewind lin3e91_chain lin3e93_sweep lin3ex4_osite lin3f02_last lin3f02_site lin3f10_guard lin3f16_older lin3f17_row lin3f79_base lin3f80_f17_row lin3i06_rear lin3i47_put lin3r_rules lin3v19_hbot lin3w37_stop lin3w41_band lin3w41_series lin3w48_c_w32_wide lin3x04_pass lin3x05_child lin3x05_guard lin3x05_one lin3x05_site.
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
(* lin3xs4_ostop (work/lin3xs4/gen_kid.py from lin3ex4_ostop.v): the occupied CHILD STOP of the wide and lift stops (marker saved, or gone with the toll paid) for ANY occupied contact:
   occCase is replaced by odd date, contact under AP and C<q.  Nothing here says that the machine never halts. *)
Import lin3ex4_ostop.
Theorem cap_sweep_next k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> 0<wideMarker d r (S q) -> 0<wideMarker d r q -> rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lowD k 3)))%Z -> lin3x05_child.occGap k ->
 C<=S C /\ S C<q /\ lin3e259_index.markerAt 2 (S C)<=P0K k /\ lin3e719_rewind.sweepable k (S C) (lin3e259_index.markerAt 2 (S C)) (S (S q-S C)).
Proof.
 intros C d r q K Ln LQ Odd Ca Gap.
 assert (Lq:0<wideMarker d r q) by exact LQ.
 destruct (lin3x05_child.occ_sweep k K Lq Odd Ca Gap) as (Cq & Mb & Sw). fold C q in Mb,Sw,Cq.
 split;[apply Nat.le_succ_diag_r|]. split;[exact Cq|]. split;[exact Mb|].
 pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 pose proof (lin3x05_site.occ_next k C K F Odd) as Ready. cbv zeta in Ready. fold d r in Ready.
 destruct (lin3e669_origin.bottom_ready k K) as [V A]. fold d r in V.
 replace (S q-S C) with (S (q-S C)) by lia.
 intros a J. destruct (Nat.eq_dec a (S (q-S C))) as [E|E];[|exact (Sw a ltac:(lia))].
 subst a. pose proof (Ready (S (q-S C))) as Kp. cbv zeta. fold d r. cbn [lin3e716_iter.savedCount] in *.
 replace (S C+S (q-S C)) with (S q) in * by lia. replace (S C+(q-S C)) with q in * by lia.
 split;[exact Ln|]. split;[|split;[exact Kp|exact (lin3e718_law.previous_valid k q K)]].
 destruct (Ready (q-S C)) as (_ & _ & Fo & _). replace (S C+(q-S C)) with q in Fo by lia.
 pose proof (proj2 (lin3e663_drift.next_bar d r q 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
 change (lin3e663_rate.retreat 0) with 17 in Dn. lia.
Qed.
Theorem cap_lift_stop n z :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> lin3w41_band.liftFour k q -> 2*(18+4*q)+12<=cntA (S n) false -> 4<=turnsLeft (S n) (tailPairs q) ->
 0<wideMarker (lowD k 3) (due k 0) (S q) -> 0<wideMarker (lowD k 3) (due k 0) q -> rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lowD k 3)))%Z -> lin3x05_child.occGap k ->
 childStopOX n (occTail n) (18+4*q) (PK k+4).
Proof.
 intros k q Ek K4 W Rm U4 Ln LQ Odd Ca Gap. assert (K7:7<=k) by lia.
 unfold childStopOX. cbv zeta. fold k q.
 intros U h a t g R Fb TD Pay. unfold occTail in TD. cbv zeta in TD. fold k q in TD.
 destruct TD as (-> & -> & -> & Cap & ->).
 destruct (cap_sweep_next k K7 Ln LQ Odd Ca Gap) as (Root & Lt & Mb & Sw).
 set (u:=S (rootDate k)) in *. set (m:=lin3e259_index.markerAt 2 u) in *. set (base:=lin3x05_one.occBottom k U).
 cbv zeta in Lt,Sw. fold q in Lt,Sw.
 destruct (lin3w37_stop.four_turns n Rm) as (E4 & Qs). fold k q in E4,Qs. rewrite E4.
 destruct (lin3w41_series.lift_series n q g (room_to_cross n K7) Rm (lin3w41_band.chooses_lift k q K7 W) Pay) as (Ser & T1 & Sm & _ & _ & _ & _).
 fold k in Ser.
 destruct (child_entered n (tailPairs q) (tailBase k q) (tailWait q) g
   (trailRuns (previousGaps k (S q)) (lin3e716_rear.putRear (lowD k 3) (due k 0) (S q) (wideMarker (lowD k 3) (due k 0) q) (lin3x05_site.occRear k U))) Fb K7 K4 Ser T1 U4 Sm Pay Cap)
   as (e0 & w & c & o1 & l1 & Run & Mg & Cc & Sz & I).
 set (v:=turnsLeft (S n) (tailPairs q)) in *. set (P:=upperP k) in *. set (b:=lastSide false v) in *. fold k in Run,Mg,Sz,I. fold P in Mg.
 pose proof (turns_small n (tailPairs q)) as U1. fold k v in U1.
 destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _).
 set (x:=if b then XK else XE).
 destruct (lin3e715_saved.saved_gaps k (S q) K7) as (Len & Tg). cbv zeta in Len.
 set (L:=wideMarker (lowD k 3) (due k 0) (S q)) in *.
 pose proof (older_count k (S q) K7) as Oc.
 assert (Q2:S q/2<=S q) by (apply Nat.Div0.div_le_upper_bound;lia).
 assert (Lq:L<=S q) by lia.
 assert (EK:PK k=2*P0K k+2) by reflexivity.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (EL:limit P=(4*P+16)*(4*P+16)) by (unfold limit;apply Nat.pow_2_r).
 pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
 assert (Tq:S (S q-u)<=P0K k+1) by lia.
 pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
 assert (Sq:P0K k*(PK k+3)=2*(P0K k*P0K k)+5*P0K k) by (rewrite EK;ring).
 assert (Sq2:(P0K k+1)*(P+3)=8*(P0K k*P0K k)+27*P0K k+19) by (rewrite EP,EK;ring).
 assert (Sq3:(4*P+16)*(4*P+16)=1024*(P0K k*P0K k)+5*(1024*P0K k)+80*80) by (rewrite EP,EK;ring).
 rewrite Sq in M1. rewrite Sq2 in M2. rewrite Sq3 in EL.
 assert (Mu4:4*(PK k+3)<=v*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Tw:tailWait q=2*q+9) by (unfold tailWait;lia). rewrite Tw in Sz.
 assert (Ne:previousGaps k (S q)<>[]) by (intro E;rewrite E in Len;cbn [length] in Len;lia).
 assert (Old:exists e1 o2 l2,lin3f79_base.StepOKL e0 o2 l2 e1 /\ rowAt 19 P b (w+L) 3 e1 /\
   forall B,den (trailRuns (previousGaps k (S q)) B) 0inf=o2 (den B 0inf)).
 { assert (Q64:64<=w) by (destruct b;lia).
   assert (Lim:w+length (previousGaps k (S q))<=limit P) by (rewrite Len,EL;clear -Sz M1 Lq Qs EK;destruct b;lia).
   assert (P128:128<=P) by (rewrite EP,EK;lia).
   assert (R19:lin3f10_guard.rOK 19) by (unfold lin3f10_guard.rOK;lia).
   pose proof (big_price P P128) as Y64.
   change (upperP k) with P in Tg.
   assert (M19:margin 19 (p4 P) (rowK b) (rowH b) w c e0).
   { destruct b;exact (lin3i06_rear.margin_mono 18 19 (p4 P) _ _ _ _ _ ltac:(lia) ltac:(pose proof (four_pos P);lia) Mg). }
   destruct (previousGaps k (S q)) as [|g0 gs];[congruence|].
   inversion Tg as [|? ? [Bd R3] Tg2];subst. cbn [length] in Lim,Len.
   assert (Jk:rowK b<>KV) by (destruct b;discriminate).
   destruct (lin3e714_train.scale_marker 19 P _ _ w c e0 g0 ltac:(lia) P128 ltac:(lia) Jk M19 Bd) as (d & Vd & Md).
   rewrite R3 in Md.
   destruct (tagged_train 19 P _ _ gs ltac:(lia) P128 Jk Tg2 (S w) d ltac:(lia) ltac:(lia) Md) as (e1 & E1 & Me).
   exists e1. do 2 eexists.
   split;[refine (lin3f79_base.vtrainC_okL (g0::gs) _ _ _);cbn [vtrain];rewrite Vd;exact E1|].
   split;[replace (w+L) with (S w+length gs) by lia;exact Me|].
   intro B. rewrite trailRuns_den,markers. reflexivity. }
 destruct Old as (e1 & o2 & l2 & Run2 & Rw1 & I2).
 destruct (lin3f80_f17_row.rewind_c 19 k u m (S (S q-u)) ltac:(lia) K7 Root Sw b (w+L) e1
   ltac:(clear -Sz Mu4 EK Big;destruct b;lia)
   ltac:(fold P;rewrite EL;clear -Sz M1 M2 Mb Lq Qs EK;destruct b;lia) Rw1)
   as (o3 & l3 & e & y & Path & Rw & Y & I3).
 fold P in Rw,Y,I3. cbn [savedCount] in Y.
 replace (u+(S q-u)) with (S q) in Y by lia. fold L in Y.
 assert (Ey:S (S q-u)*(P+3)=S (q-u)*(P+3)+(4*PK k+11)).
 { replace (S (S q-u)) with (S (S (q-u))) by lia. rewrite (Nat.mul_succ_l (S (q-u))). lia. }
 rewrite Ey in Y.
 exists e,y. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Path))|].
 split;[exact Rw|].
 split;[rewrite Nat.mul_add_distr_r;clear -Y Sz;destruct b;lia|].
 split;[rewrite Nat.mul_add_distr_r;clear -Y Sz Mb Qs;destruct b;lia|].
 rewrite I,I2. unfold lin3x05_site.occRear. cbv zeta. fold u m base q.
 rewrite (proj1 (lin3i47_put.put_rear (lowD k 3) (due k 0) u m q base ltac:(lia))).
 replace (S (S q)-u) with (S (S q-u)) by lia. rewrite I3. reflexivity.
Qed.
Theorem cap_lift_law n z :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> lin3w41_band.liftFour k q -> 2*(18+4*q)+12<=cntA (S n) false ->
 rootDate k<q ->
 siteLawOX n (occTail n).
Proof.
 intros k q Ek K4 W Rm Choice U c Site. assert (K7:7<=k) by lia.
 destruct (lin3xe9_pass.last_rows k K7 Choice) as (In & Te & M & Fit & Fo & Di).
 destruct (lin3ex4_osite.occ_lift_site n U c K7 W Rm Site In Te M Fit Fo Di) as (mid & Run & Pay & At).
 destruct (lin3f02_site.four_single n K4) as (E & One).
 destruct (lin3w41_series.lift_series n q (lin3e710_exact.externalGap k q) (room_to_cross n K7) Rm (lin3w41_band.chooses_lift k q K7 W) Pay) as (_ & _ & _ & _ & _ & X & N).
 destruct (lin3f02_last.tail_child n (Fb1R (S n)) _ _ _ _ _ mid E One X N At) as (dst & P & F).
 exists dst. split;[exact (progress_trans _ _ _ _ Run P)|].
 do 5 eexists. split;[|exact (conj Pay F)].
 unfold occTail. cbv zeta. fold k q.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact (lin3w41_band.liftcap k q ltac:(lia) (lin3w41_band.chooses_lift k q K7 W))|reflexivity].
Qed.
Theorem cap_gone_stop n z :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> (64<=lin3e83_law.pK k)%Z -> lin3w41_band.liftFour k q ->
 (lin3e27_geo.lam2*lin3e27_geo.lam2*2^37*2^lin3e83_law.pK k<=3*lin3i20_start.cL20*4096*lin3e699_pin.measured k q)%Z ->
 2*(18+4*q)+12<=cntA (S n) false -> 4<=turnsLeft (S n) (tailPairs q) -> rootDate k<q -> 2*(8*k+64)<=rootDate k ->
 0<wideMarker (lowD k 3) (due k 0) q -> rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lowD k 3)))%Z -> lin3x05_child.occGap k ->
 childStopOX n (occTail n) (18+4*q) (PK k+4).
Proof.
 intros k q Ek K4 P64 W Tt Rm U4 Cq Big Lq Odd Ca Gap. unfold childStopOX. cbv zeta.
 intros U h a t g R Fb TD Pay. unfold occTail in TD. cbv zeta in TD. fold k q in TD.
 destruct TD as (-> & -> & -> & Cap & ->). assert (K7:7<=k) by (clear - Ek;lia).
 destruct (lin3x05_child.occ_sweep k K7 Lq Odd Ca Gap) as (Lt & Mb & Sw).
 refine (lin3xe9_child.child_rear n z _ _ _ _ _ _ _ _ _ (S (rootDate k)) (lin3e259_index.markerAt 2 (S (rootDate k))) (lin3x05_one.occBottom k U) Fb g Pay Cap (Nat.le_succ_diag_r _) Lt Mb Sw);assumption.
Qed.

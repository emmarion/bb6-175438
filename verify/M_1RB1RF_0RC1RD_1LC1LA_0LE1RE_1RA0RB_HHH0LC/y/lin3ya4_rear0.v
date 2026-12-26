(* lin3ya4_rear0 (stage lin3ya4; written by work/lin3ya4/gen_rear.py): THE CHILD'S STOP OVER ANY REAR AND ANY ROOT ROW.
   RootSweep k u m : the root row can be read backwards from the turn q down to the date u, where the marker is m (and from q+1, when marker 0 is still there).  This is all a stop asks of the root.
   RearLaw / RearRead / RearStop : the walk from the site to the child, and the child's pass over the older pairs and the root row, for a rear rearAfter d r u m (S (q-u)) B with B free.
   read_lift : lin3ya8_z_xs4_ostop.cap_lift_stop with occRear replaced by that rear.   sweep_miss : the root behind the shorter child (date S C, odd C, early).
   No level cap; no level, no step bound. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e27_geo lin3e41_tow lin3e653_start lin3e699_pin lin3e786_fields lin3e786_switch lin3e83_law lin3e9_unit lin3f01_enter lin3f01_trail lin3i20_start.
From L3 Require lin3ya8_z_xe9_child lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law lin3e705_gate lin3e707_token lin3xs6_z_e714_train lin3e715_saved lin3e716_rear lin3xs6_z_f10_guard lin3f79_base lin3xs6_z_f80_f17_row lin3xs6_z_i06_rear lin3i47_put lin3w37_stop lin3w41_band lin3w41_series lin3x05_child lin3x05_guard lin3x05_one lin3x05_site.
From L3 Require lin3x48_gstop lin3xs4_stop lin3xs4_kid lin3e716_iter lin3f02_child lin3e91_chain lin3xe4_stop lin3e669_origin lin3e663_drift lin3e663_rate lin3e718_law.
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
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3e331_unit lin3f02_site lin3e112_join lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e213_train lin3e659_bound lin3e716_iter lin3e719_rewind lin3e504_hist lin3e714_train lin3xs6_z_e714_train lin3e707_token lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3e716_rear lin3e715_saved lin3e93_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3v19_hbot lin3xs6_z_v19_hbot lin3x04_pass lin3xs6_z_x04_pass.
From L3 Require Import lin3ex4_ostop lin3xs6_z_ex4_ostop.
From L3 Require Import lin3xs4_ostop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Local Open Scope nat_scope.
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation due := lin3e504_hist.due.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Notation tailRel := (list run->nat->nat->nat->N->list run->Prop).
Local Notation tdT := lin3x48_gstop.tdT.
Definition RootSweep k u m : Prop := let q:=lastTurn k in rootDate k<=u /\ u<q /\ m<=P0K k /\ lin3e719_rewind.sweepable k u m (S (q-u)) /\
 (0<wideMarker (lowD k 3) (due k 0) (S q) -> lin3e719_rewind.sweepable k u m (S (S q-u))).
Definition rearOf k u m B := lin3e716_iter.rearAfter (lowD k 3) (due k 0) u m (S (lastTurn k-u)) B.
Definition RearLaw n (TD:tdT) : Prop := forall rear c,lin3xs4_stop.siteR n rear c -> exists dst,c -[tm]->+ dst /\ exists h a t g R,TD rear h a t g R /\ (L6K (level n)<=g)%N /\
 lin3f02_child.atChild (S n) (lin3e91_chain.Fb1R (S n)) (tailSeed (S n)+1) (trlG (level n) g (finalPlan n h)) (rearRuns n h a t g R) dst.
Definition RearRead n (TD:tdT) u m (hh c0:nat) : Prop := let k:=level n in let q:=lastTurn k in let P:=upperP k in
 forall B h a t g R Fb,TD (rearOf k u m B) h a t g R -> (L6K k<=g)%N ->
  exists e y obj len,lin3f79_base.StepOKL (scE (S n) Fb) obj len e /\ rowAt 19 P false y 3 e /\
   turnsLeft (S n) hh*(PK k+3)+S (q-u)*(P+3)+c0<=y /\ y<=turnsLeft (S n) hh*(PK k+3)+S (q-u)*(P+3)+c0+3+2*P0K k /\
   incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den B 0inf).
Definition RearStop n hh cb : Prop := lin3xs4_kid.sizes n hh cb /\ exists TD,RearLaw n TD /\ forall u m,RootSweep (level n) u m -> RearRead n TD u m hh cb.
(* the tail of the switched and full MergeFour stops: one gap of the root row put back *)
Definition putTail n : tdT := fun rear h a t g R => let k:=level n in let q:=lastTurn k in let d:=lowD k 3 in let r:=due k 0 in
 h=tailPairs q /\ a=tailBase k q /\ t=tailWait q /\ (Z.of_N g<=64*p4 (upperP k))%Z /\ R=trailRuns (previousGaps k (S q)) (lin3e716_rear.putRear d r (S q) (wideMarker d r q) rear).
Theorem sweep_miss k : 7<=k -> 0<wideMarker (lowD k 3) (due k 0) (lastTurn k) -> rootDate k mod 2=1 -> lin3xe4_stop.early k -> lin3x05_child.occGap k -> RootSweep k (S (rootDate k)) (lin3e259_index.markerAt 2 (S (rootDate k))).
Proof.
 intros K Lm Odd Ea Gap. set (C:=rootDate k) in *. set (q:=lastTurn k) in *. set (d:=lowD k 3) in *. set (r:=due k 0) in *.
 destruct (lin3xe4_stop.miss_sweep k K Lm Odd Ea Gap) as (Cq & Mb & Sw). fold C d r q in Cq,Mb,Sw.
 split;[fold C;lia|]. split;[exact Cq|]. split;[exact Mb|]. split;[exact Sw|]. fold q d r. intro Ln.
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
Theorem read_lift n z u m :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> lin3w41_band.liftFour k q -> 2*(18+4*q)+12<=cntA (S n) false -> 4<=turnsLeft (S n) (tailPairs q) ->
 0<wideMarker (lowD k 3) (due k 0) (S q) -> RootSweep k u m -> RearRead n (putTail n) u m (18+4*q) (PK k+4).
Proof.
 intros k q Ek K4 W Rm U4 Ln (Root & Lt & Mb & _ & Sw0). fold k q in Root,Lt,Mb,Sw0. pose proof (Sw0 Ln) as Sw. clear Sw0. assert (K7:7<=k) by lia.
 unfold RearRead. cbv zeta. fold k q.
 intros base h a t g R Fb TD Pay. unfold putTail in TD. cbv zeta in TD. fold k q in TD.
 destruct TD as (-> & -> & -> & Cap & ->).
 destruct (lin3w37_stop.four_turns n Rm) as (E4 & Qs). fold k q in E4,Qs. rewrite E4.
 destruct (lin3w41_series.lift_series n q g (room_to_cross n K7) Rm (lin3w41_band.chooses_lift k q K7 W) Pay) as (Ser & T1 & Sm & _ & _ & _ & _).
 fold k in Ser.
 destruct (child_entered n (tailPairs q) (tailBase k q) (tailWait q) g
   (trailRuns (previousGaps k (S q)) (lin3e716_rear.putRear (lowD k 3) (due k 0) (S q) (wideMarker (lowD k 3) (due k 0) q) (rearOf k u m base))) Fb K7 K4 Ser T1 U4 Sm Pay Cap)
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
   assert (R19:lin3xs6_z_f10_guard.rOK 19) by (unfold lin3xs6_z_f10_guard.rOK;lia).
   pose proof (big_price P P128) as Y64.
   change (upperP k) with P in Tg.
   assert (M19:margin 19 (p4 P) (rowK b) (rowH b) w c e0).
   { destruct b;exact (lin3xs6_z_i06_rear.margin_mono 18 19 (p4 P) _ _ _ _ _ ltac:(lia) ltac:(pose proof (four_pos P);lia) Mg). }
   destruct (previousGaps k (S q)) as [|g0 gs];[congruence|].
   inversion Tg as [|? ? [Bd R3] Tg2];subst. cbn [length] in Lim,Len.
   assert (Jk:rowK b<>KV) by (destruct b;discriminate).
   destruct (lin3xs6_z_e714_train.scale_marker 19 P _ _ w c e0 g0 ltac:(lia) P128 ltac:(lia) Jk M19 Bd) as (d & Vd & Md).
   rewrite R3 in Md.
   destruct (tagged_train 19 P _ _ gs ltac:(lia) P128 Jk Tg2 (S w) d ltac:(lia) ltac:(lia) Md) as (e1 & E1 & Me).
   exists e1. do 2 eexists.
   split;[refine (lin3f79_base.vtrainC_okL (g0::gs) _ _ _);cbn [vtrain];rewrite Vd;exact E1|].
   split;[replace (w+L) with (S w+length gs) by lia;exact Me|].
   intro B. rewrite trailRuns_den,markers. reflexivity. }
 destruct Old as (e1 & o2 & l2 & Run2 & Rw1 & I2).
 destruct (lin3xs6_z_f80_f17_row.rewind_c 19 k u m (S (S q-u)) ltac:(lia) K7 Root Sw b (w+L) e1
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
 rewrite I,I2. unfold rearOf. fold q.
 rewrite (proj1 (lin3i47_put.put_rear (lowD k 3) (due k 0) u m q base ltac:(lia))).
 replace (S (S q)-u) with (S (S q-u)) by lia. rewrite I3. reflexivity.
Qed.

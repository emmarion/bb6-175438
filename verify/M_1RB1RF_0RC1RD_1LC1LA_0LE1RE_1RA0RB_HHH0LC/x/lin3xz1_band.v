(* lin3xz1_band (stage lin3xz1; written by work/lin3xz1/gen9.py): THE EVEN BAND AP .. 8.67 X, THE ROW ONE SHORT OF ITS DEADLINE: lin3xz3_band.bandRow, any row, any floor f.
   deep_read_slot1, two_trains1 : a strip past AP and two trains from the front F1;   band_read1 : bandSlot from F1 has THE SAME EXIT FRONT as lin3xz3_band.band_slot.
   band_edge (deadline S x, no layer), band_raised (deadline S (S x), marker 0 of S x gone).  The visit is lin3xz3_band.band_visit at S x.  No level cap, no width, no test. *)
From L3 Require lin3xz3_band lin3xz3_train lin3xz3_deep lin3xz1_drops lin3xz1_read1 lin3xz1_walk lin3ya4_miss1 lin3xx3_read lin3xx3_fit.
Module Strip.
From L3 Require lin3ya8_z_xt2_prod lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3xs6_z_e727_six lin3xs6_z_h97_link lin3xs6_z_v13_scan lin3xs6_z_i42_link lin3ya8_z_xu3_core lin3ya8_z_xu3_back lin3xu3_core.
From L3 Require lin3xt2_prod lin3xt2_site lin3xt2_read lin3xf1_root lin3x05_guard lin3x05_slot lin3x05_one lin3xe3_root lin3xu2_root lin3xu2_enter lin3xu9_visit lin3xu9_cast lin3xu9_res lin3xu3_back lin3xv7_num lin3xv7_read lin3v13_scan lin3v13_link lin3xs4_parts lin3w23_marker lin3e83_law lin3e727_six lin3i09_trail lin3h97_link lin3i03_meter lin3e716_iter lin3e720_land lin3e786_switch lin3e504_hist lin3e669_origin lin3e669_align lin3exk_root lin3exk_contact lin3xd0_row lin3xt9_core.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper lin3xv7_num.
From L3 Require Import lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
From L3 Require lin3xx7_strip lin3xv7_root lin3xw4_read lin3xw4_num lin3xw4_visit lin3xv7_three lin3xv7_root lin3xv7_read lin3f23_bottom lin3e723_intro lin3e722_price lin3e271_full lin3e42_fast lin3e39_sz lin3h97_link.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.

Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ tollL AP KR shortCost shortToken LpN.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Notation StepM := lin3i03_meter.StepM.
Local Notation vitemVM_ok := lin3i03_meter.vitemVM_ok.
Local Notation stateG := lin3xs6_z_i42_link.stateG.
Section Deep.
Variables (P f h i:nat) (x:Z).
Hypothesis Rg : RegSz P.
Hypothesis Ch : ChSz P.
Hypothesis M4 : (P mod 4=0)%nat.
Hypothesis X3 : (x mod 4=3)%Z.
Hypothesis H2 : (2<=h)%nat.
Hypothesis J : (h+S i<P)%nat.
Hypothesis J2 : (S i+f<=P)%nat.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis W : windowed P h x.
Hypothesis Sl : exists a b G,highSlot P x a b G.
Hypothesis On : onStrip P (S i) x.
Local Notation grow1 b := (match b with None => 2*P+6 | Some _ => 4*P+12 end).
Theorem deep_read1 mg g r y s : r<4 -> (Z.of_N g<=64*p4 (Pnx P))%Z -> lin3xw4_num.roomFor P i x g r ->
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> stateG mg P (lin3f27_link.F1,3) y s ->
 exists o l e,StepM s o l e /\ lin3xs6_z_e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 0 (y+2*P+6) r e /\
  forall R,den (highBack P i x g R) 0inf=o (den R 0inf).
Proof.
 intros R4 Gu Rm R0 R1 Y Lim Fr. pose proof (lin3xz3_deep.deep_facts P f h i x Rg Ch M4 X3 H2 J J2 Fo W Sl On) as Fa. pose proof (proj1 Rg) as Big.
 unfold highBack. unfold lin3xw4_num.roomFor in Rm. destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & Cb & C4 & _).
 pose proof (lin3xv7_num.rung_rest P (S i) n T g r ltac:(lia) ltac:(lia) N R4 Gu (proj1 Cb) Rm) as Rs. subst q.
 unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v]))=S (S i)) by (rewrite length_map,length_app;cbn [length];lia).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v])) as [|m0 ms] eqn:Em;[discriminate|].
 replace (P-S i+(P-n)+n+3) with (S (2*P+2-S i)) by lia.
 exact (lin3xz1_drops.read_drops1 mg P f m0 ms (2*P+2-S i) _ _ r y s Big Fo ltac:(exact (lin3xz1_drops.rung_up P (S i) g n T ltac:(lia) N ltac:(lia) Gu (proj1 Cb))) R0 R1 All Tk T0 ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));lia) ltac:(rewrite Lm;lia) Rs Y Lim Fr).
Qed.
Theorem deep_read_slot1 mg g b y s : lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> lin3xw4_read.deepRead P i x g b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> stateG mg P (lin3f27_link.F1,3) y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3xs6_z_i42_link.stateG (mg+1) (Pnx P) (lin3xw4_read.frontD b,3) (y+grow1 b) e /\
  forall R,den (highBack P i x g (runsB P b R)) 0inf=o (den R 0inf).
Proof.
 intros R0 R1 (Gu & Rd) Y Lim Fr. pose proof (proj1 Rg) as Big. destruct b as [gf|].
 - destruct Rd as (Rm & Pb & Rb).
   destruct (deep_read1 mg g 1 y s ltac:(lia) Gu Rm R0 R1 Y Lim Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
   assert (R:(1<=mg+1)%Z) by (unfold lin3xs6_z_f10_guard.rOK in R1;lia).
   destruct (lin3ya8_z_xu3_core.lone_word (mg+1) P 0 (y+2*P+6) e1 gf ltac:(lia) R ltac:(lia) M4 Ch ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ S1 (vitemVM_ok _ _ _ It))|]. split.
   + unfold lin3xw4_read.frontD. replace (y+(4*P+12)) with (y+2*P+6+0+(2*P+3)+3) by lia. exact End.
   + intro R'. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - destruct (deep_read1 mg g 3 y s ltac:(lia) Gu Rd R0 R1 Y Lim Fr) as (o & l & e & S1 & M1 & D1).
   exists o,l,e. split;[exact S1|]. split;[|exact D1]. unfold lin3xw4_read.frontD. replace (y+(2*P+6)) with (y+2*P+6) by lia. exact M1.
Qed.
End Deep.
End Strip.
Module Train.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e525_tick lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i42_link lin3xs6_z_i42_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Notation endRes := lin3exi_bottom.endRes.
Local Notation fitF := lin3xx3_fit.fitF.
Local Notation StepX := lin3xu3_core.StepX.
Local Notation frontX := lin3ya8_z_xu3_core.frontX.
Local Notation trainX := lin3ya4_miss1.trainX.
Section Two.
Variables (P f:nat).
Hypothesis Fo : lin3xx3_fit.floorOK P f.
(* K1 in front: the first train ends on KE of residue 2, the second goes on without a join; the end is the same register as from FE *)
Theorem two_trains1 K n (g0:N) gs (r0 fee:N) mg q s : Forall (fitF P f) (g0::gs) -> (forall b,endRes b (g0::gs)=2) -> 1<=K<=2*P -> f+1<=n<=P -> length (g0::gs)+K+n=2*P+2 ->
 fitF P f r0 -> rN r0=2 -> fitF P f fee -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> stateG mg P (F1,3) q s ->
 exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) KV 1 (q+2*P+7) (rN fee) e /\
  forall T,den (trailRuns (g0::gs) (runsA K (Some r0) (runsA n (Some fee) T))) 0inf=o (den T 0inf).
Proof.
 pose proof Fo as (Big & Fl1 & Fl2 & _). assert (Fl3:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia). clear Fl2.
 intros Fit Last Kb Nb Sum Rf Rr Fe O0 O1 Q Lim H. set (C:=Pnx P) in *. cbn [length] in Sum. assert (R:(1<=mg+1)%Z) by (unfold rOK in O1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (lin3xx3_fit.floor_le P f Fo) as Hf. pose proof (lin3e714_train.big_price C ltac:(unfold C,Pnx;lia)) as X1.
 assert (Cost:forall j,j<=4*P+13 -> (BQ (q+j)<=p4 f)%Z) by (intros j J;apply (lin3xx3_fit.cost_f P f);[exact Fo|lia]).
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as LC. assert (Q64:64<=q) by (unfold C,Pnx in Q;lia).
 inversion_clear Fit as [|? ? F0 Fg]. unfold lin3xx3_fit.fitF in F0,Rf,Fe. fold C in F0,Rf,Fe.
 pose proof (Cost 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0. pose proof (BQ_ge q) as B0.
 assert (Mk:exists a,vmk s g0=Some a /\ margin (mg+1) (p4 C) K1 0 (S q) (rN g0) a).
 { unfold stateG in H;cbn [fst snd fK sH] in H.
   pose proof (lift_any mg (p4 P) C K1 0 q 3 s O0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
   exact (bank_marker (mg+1) (p4 C) K1 0 q 3 s g0 R ltac:(lia) X1 Q64 ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)). }
 destruct Mk as (a & E0 & H0).
 destruct (lin3xz1_read1.marks_K1 (mg+1) (p4 C) (p4 f) gs R X1 ltac:(lia) ltac:(eapply Forall_impl;[|exact Fg];intros z Hz;exact Hz) (S q) (rN g0) a ltac:(lia)
   ltac:(intros j J;replace (S q+j) with (q+S j) by lia;apply Cost;lia) H0) as (s1 & E1 & H1).
 pose proof (Last 0) as Lr. cbn [lin3exi_bottom.endRes] in Lr. rewrite Lr in H1.
 destruct (scale_six (mg+1) C K1 0 K R ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) (S q+length gs) s1 ltac:(lia) ltac:(lia) H1) as (s2 & E2 & H2).
 set (b:=S (length gs)+K) in *. replace (S q+length gs+K) with (q+b) in H2 by (unfold b;lia). pose proof (Cost b ltac:(unfold b;lia)) as C2.
 destruct (bank_end (mg+1) (p4 C) K1 0 (q+b) s2 r0 KE 1 (2+(q+b)) R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H2 ltac:(lia) ltac:(lia) eq_refl) as (s3 & E3 & H3).
 rewrite Rr in H3. replace (2+(q+b)) with (q+(b+2)) in H3 by lia.
 destruct (scale_six (mg+1) C KE 1 n R ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) (q+(b+2)) s3 ltac:(lia) ltac:(unfold b;lia) H3) as (s4 & E4 & H4).
 replace (q+(b+2)+n) with (q+(2*P+4)) in H4 by (unfold b;lia). pose proof (Cost (2*P+4) ltac:(lia)) as C5.
 destruct (bank_end (mg+1) (p4 C) KE 1 (q+(2*P+4)) s4 fee KV 1 (3+(q+(2*P+4))) R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H4 ltac:(lia) ltac:(lia) eq_refl) as (s5 & E5 & H5).
 replace (3+(q+(2*P+4))) with (q+2*P+7) in H5 by lia.
 assert (Y1:vobj s (OA ((g0::gs)++dtsN K) r0)=Some s3) by (cbn [vobj app vtrain];rewrite E0,vtrain_app,E1,E2;exact E3).
 assert (Y2:vobj s3 (OA ([]++dtsN n) fee)=Some s5) by (cbn [vobj app];rewrite E4;exact E5).
 do 2 eexists. exists s5. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ Y1) (fullM_motion _ _ _ _ Y2))|]. split;[exact H5|].
 intro T. rewrite (view_unit (g0::gs) K r0 _ ltac:(lia)).
 change (runsA n (Some fee) T) with (trailRuns [] (runsA n (Some fee) T)). rewrite (view_unit [] n fee _ ltac:(lia)). reflexivity.
Qed.
End Two.
End Train.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e111_marg lin3e554_source lin3e653_start lin3e671_law lin3v13_scan lin3xs6_z_v13_scan.
From L3 Require lin3e20_zone lin3e573_order lin3e716_iter lin3e725_tag lin3e766_roll lin3f27_link lin3h97_row lin3i42_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e714_train lin3xs6_z_e714_train lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e594_prefix lin3e716_iter lin3e725_tag lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3h97_scan lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3xs6_z_i03_scan lin3i44_tape lin3xs6_z_i44_tape.
From L3 Require Import lin3v11_tie lin3xs6_z_v11_tie lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_link lin3xs6_z_v13_link lin3x92_scan lin3xs6_z_x92_scan.
From L3 Require lin3e331_unit.
From L3 Require lin3h24_two lin3e111_int lin3e767_fund lin3e768_prior lin3w01_ties lin3exi_bottom lin3e40_w4 lin3e38_sz lin3e9_unit lin3xv4_visit lin3xv4_read lin3ya8_z_xv4_read lin3ya8_z_xt2_read lin3xt2_even lin3e695_drop lin3e570_row lin3e729_caller lin3e722_price lin3e565_seed lin3e565_tail lin3e766_growth lin3e663_drift lin3e664_head lin3e675_zero lin3e716_rear lin3e108_end lin3xe5_cut lin3x11_guard lin3h78_wide lin3w11_rows lin3w12_rowg lin3f56_lean lin3i49_form lin3i41_prices lin3e735_fee lin3f27_link.
From L3 Require lin3e664_solid lin3e544_head lin3e530_ledger lin3e566_stream lin3xw4_visit lin3xw4_num lin3xw4_read lin3xw4_res lin3xw4b_read lin3xv9_deep lin3xv7_read lin3xv7_root lin3xu9_mark lin3xu2_core lin3xu2_row lin3xu2_seed lin3ya8_z_xu3_core lin3xu3_back lin3e288_reserve lin3exk_root lin3xu3_num lin3e776_enough lin3e42_fast lin3e39_sz lin3h101_row lin3e724_tok lin3e722_gap lin3e768_prior lin3e767_fund lin3e570_slots lin3e566_core lin3e669_align lin3e525_tick lin3e594_prefix lin3e774_residue lin3e772_index lin3e271_full lin3e9_unit lin3e39_inst.
From L3 Require Import lin3ya8_z_xv4_link.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Transparent rearAfter savedCount.
Local Open Scope nat_scope.
Local Notation AP := lin3e9_unit.AP.
Local Notation scale := lin3e774_residue.scale.
Local Notation rN := lin3e105_skel.rN.
Local Notation fitF := lin3xx3_fit.fitF.
Local Notation slotRead := lin3xx7_law.slotRead.
Local Notation slot0 := lin3xy6_law.slot0.
Section Band.
Variables (d:ldat) (r:Z) (x i f:nat).
Hypothesis H : lin3xz3_band.bandRow d r x i f.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Local Notation slotB back := (lin3xw4_visit.deepSlot back d y (lin3e729_caller.returnFields d r x)).
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation slotF1 := lin3xz1_walk.slotF1.
Lemma strip_read1 n mg : S n+f<=P -> lin3xu2_core.onStrip P (S n) y -> rOK mg -> rOK (mg+1) -> slotF1 P mg (lin3xw4_link.deepFront x) (slotB (fun P=>lin3xu2_row.highBack P n)).
Proof.
 intros Nf On R0 R1. destruct (lin3xz3_band.slot_fee d r x i f H) as (js & g & b & F & _ & (Gu & Fe) & Em). pose proof (lin3xz3_band.high_slot d r x i f H) as Hs. pose proof (lin3xz3_band.row_mod d r x i f H) as X3.
 pose proof H as (RA & Pl & _ & _ & _ & _ & _ & _ & (_ & H2 & Hf & W & _) & _). pose proof RA as (Rg & Ch & _). pose proof (proj1 (proj2 Pl)) as D4. pose proof (proj1 (lin3xz3_band.adic d r x i f H)) as Fo. pose proof (proj1 Rg) as Big. destruct (lin3xz3_band.half_f d r x i f H) as (F2 & F1).
 assert (J:dh d+S n<P) by lia.
 assert (Dr:lin3xw4_read.deepRead P n y g b).
 { split;[exact Gu|]. destruct b as [gf|].
   - destruct Fe as ((b0 & c0 & Eg & Eb & Ec) & _ & _ & Pb & Rb). split;[rewrite Eg;exact (lin3xz3_deep.room_zero P f (dh d) n y Rg Ch D4 X3 H2 J Nf Fo W Hs On b0 c0 RA Eb Ec)|exact (conj Pb Rb)].
   - destruct Fe as (Fl & Fr3). exact (lin3xz3_deep.room_two P f (dh d) n y Rg Ch D4 X3 H2 J Nf Fo W Hs On g Fl Gu Fr3). }
 assert (Ff:lin3xw4_read.frontD b=lin3xw4_link.deepFront x) by (unfold lin3xw4_link.deepFront;rewrite <-Em;destruct b;reflexivity).
 unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff. intros q s Q1 Q2 Fr.
 destruct (Strip.deep_read_slot1 P f (dh d) n y Rg Ch D4 X3 H2 J Nf Fo W Hs On mg g b q s R0 R1 Dr Q1 Q2 Fr) as (o & l & e & A & C & E).
 exists o,l,e. eexists. split;[exact A|]. split;[exact C|]. assert (Gr:1<=match b with None => 2*P+6 | Some _ => 4*P+12 end<=4*P+13) by (destruct b;lia). split;[lia|]. split;[lia|exact E].
Qed.
Lemma train_read1 mg : (512*scale P<15*chargeAt P y)%Z -> rOK mg -> rOK (mg+1) -> slotF1 P mg (lin3xw4b_link.trainFront x) (slotB (fun P0=>lin3xu2_row.leanBack P0 (P0-f-1))).
Proof.
 intros Hi R0 R1. destruct (lin3xz3_band.slot_fee d r x i f H) as (js & g & b & F & _ & (Gu & Fe) & Em). pose proof (lin3xz3_band.fall_nums d r x i f H Hi) as Nm.
 pose proof H as (RA & Pl & _). pose proof RA as (Rg & Ch & _). pose proof (proj1 (lin3xz3_band.adic d r x i f H)) as Fo. pose proof (proj1 Rg) as Big. destruct (lin3xz3_band.half_f d r x i f H) as (F2 & F1). pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in Bg.
 unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F.
 destruct (lin3xu2_core.cascadeH P (P-f-1) y) as [ws [[[q0 n] T] v]] eqn:Ec. destruct Nm as (Len & N & Q & All & Rb & Rm & _).
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 pose proof (lin3e774_residue.scale_pos P) as X1. assert (Sq:(scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;nia).
 pose proof (lin3xu9_mark.scale_mono f P ltac:(lia)) as Hh. pose proof (lin3e774_residue.scale_pos f) as H1.
 assert (Hs:p4 f=scale f) by apply lin3xv7_root.p4_scale.
 assert (Sx:Z.to_N (Z.of_nat (6*lin3k_phi.Lp q0+2)-2)=lin3e525_tick.sixGap q0) by (rewrite <-lin3xe3_bottom.six_as;lia).
 assert (Fit:Forall (fitF P f) (lin3xu2_row.dropped ((lin3xu2_core.sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q0+2)))).
 { unfold lin3xu2_row.dropped. apply Forall_app. split.
   - rewrite Forall_map. cbn [app]. constructor.
     + unfold lin3xx3_fit.fitF,lin3xu2_core.sixLabel. pose proof (lin3e17_law.LpN_Z P) as LP. fold (scale (S P)) in LP. rewrite lin3e774_residue.scaleS in LP. lia.
     + eapply Forall_impl;[|exact All]. intros z Hz. cbv beta in Hz. unfold lin3xx3_fit.fitF. lia.
   - constructor;[|constructor]. rewrite Sx. exact (lin3xx3_read.six_fit P f q0 Fo ltac:(lia) ltac:(lia)). }
 assert (Le:forall b0,lin3exi_bottom.endRes b0 (lin3xu2_row.dropped ((lin3xu2_core.sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q0+2)))=2).
 { intro b0. unfold lin3xu2_row.dropped. rewrite lin3exi_bottom.endRes_snoc,Sx. exact (lin3e111_int.six_res q0). }
 assert (Ln:length (lin3xu2_row.dropped ((lin3xu2_core.sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q0+2)))=P-f+2) by (unfold lin3xu2_row.dropped;rewrite length_app,length_map,length_app;cbn [length] in *;lia).
 set (ds:=lin3xu2_row.dropped ((lin3xu2_core.sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q0+2))) in *. destruct ds as [|g0 gs] eqn:Ed;[cbn [length] in Ln;lia|].
 set (r0:=Z.to_N (-T-8*Z.of_N (lin3b1_jump.LpN q0)-6)).
 assert (Rf:fitF P f r0) by (unfold lin3xx3_fit.fitF,r0;rewrite Hs,Pn;clear - Rb Sq H1 X1;lia).
 assert (Rz:(0<= -T-8*Z.of_N (lin3b1_jump.LpN q0)-6)%Z) by (clear - Rb H1;lia).
 assert (Fg:fitF P f g).
 { unfold lin3xx3_fit.fitF. split;[|exact Gu]. rewrite Hs. destruct b as [gf|];[destruct Fe as (_ & _ & A & _)|destruct Fe as (A & _)];clear - A Hh Sq X1;lia. }
 assert (Sh:forall Y,lin3xu2_row.leanBack P (P-f-1) y g Y=trailRuns (g0::gs) (runsA q0 (Some r0) (runsA n (Some g) Y))) by (intro Y;unfold lin3xu2_row.leanBack;rewrite Ec;fold ds;rewrite Ed;reflexivity).
 pose proof (fun q s=>Train.two_trains1 P f Fo q0 n g0 gs r0 g mg q s Fit Le ltac:(lia) ltac:(lia) ltac:(lia) Rf (lin3xv9_fall.mod4_two _ Rz Rm) Fg R0 R1) as Rd.
 unfold lin3xw4b_link.trainFront. intros q s Q1 Q2 Fr. destruct (Rd q s Q1 ltac:(lia) Fr) as (o & l & e & Run & Mg & D). destruct b as [gf|];rewrite <-Em.
 - destruct Fe as (_ & Rm1 & _ & Pb & Rb3). rewrite Rm1 in Mg.
   pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   destruct (lin3ya4_miss1.older_word 1 P (le_n _) ltac:(lia) gf (mg+1) (q+2*P+7) e Ch Pb Rb3 R1 ltac:(unfold Pnx in Q1;lia) ltac:(unfold lin3e723_train.wideEnough;lia) Mg) as (o2 & l2 & e2 & Run2 & M2 & D2).
   do 2 eexists. exists e2. eexists. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run Run2)|]. split;[exact M2|]. split;[lia|]. split;[lia|]. intro Y. rewrite Sh,D,D2. reflexivity.
 - destruct Fe as (_ & Rs). rewrite Rs in Mg. exists o,l,e. eexists. split;[exact Run|]. split;[exact Mg|]. split;[lia|]. split;[lia|]. intro Y;rewrite Sh;exact (D Y).
Qed.
(* THE SLOT FROM F1: the exit front of lin3xz3_band.band_slot *)
Theorem band_read1 mg : rOK mg -> rOK (mg+1) -> slotF1 P mg (lin3xz3_band.bandFront P y x) (lin3xz3_band.bandSlot f d r x).
Proof.
 intros R0 R1. unfold lin3xz3_band.bandFront. destruct (lin3xz3_band.lowSide P y) eqn:Sd;pose proof Sd as Sd';unfold lin3xz3_band.lowSide in Sd'.
 - apply Z.leb_le in Sd'. destruct (lin3xz3_band.strip_at d r x i f H Sd') as (Nf & On). intros q s Q1 Q2 Fr. destruct (strip_read1 _ mg Nf On R0 R1 q s Q1 Q2 Fr) as (o & l & e & q1 & B1 & B2 & B3 & B4 & B5).
   exists o,l,e,q1. split;[exact B1|]. split;[exact B2|]. split;[exact B3|]. split;[exact B4|]. intro R. rewrite <-B5. unfold lin3xz3_band.bandSlot,lin3xw4_visit.deepSlot,lin3xz3_band.bandBack. cbv zeta. rewrite Sd. reflexivity.
 - apply Z.leb_gt in Sd'. intros q s Q1 Q2 Fr. destruct (train_read1 mg Sd' R0 R1 q s Q1 Q2 Fr) as (o & l & e & q1 & B1 & B2 & B3 & B4 & B5).
   exists o,l,e,q1. split;[exact B1|]. split;[exact B2|]. split;[exact B3|]. split;[exact B4|]. intro R. rewrite <-B5. unfold lin3xz3_band.bandSlot,lin3xw4_visit.deepSlot,lin3xz3_band.bandBack. cbv zeta. rewrite Sd. reflexivity.
Qed.
Lemma band_tags : lin3e725_tag.pricesFit d r (S x) (x/2).
Proof. exact (lin3e725_tag.tags_before d r x (x/2) (proj1 (proj2 H)) (lin3xz3_band.half_le x) (lin3xz3_band.marks d r x i f H)). Qed.
(* the visit is lin3xz3_band.band_visit at the last date S x *)
Theorem band_edge mg fr lo hi : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S x)+4<=limit P ->
 walkB mg P (fr,3) (lin3xz3_band.bandFront P y x,3) lo hi (rowGrow d r x (S x)) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) (S x) (lin3xz3_band.bandSlot f d r x T)).
Proof.
 intros R0 R1 Lo Hi. pose proof H as (((Big & _) & _) & _ & _ & _ & X12 & _).
 pose proof (lin3xz1_walk.zero_walk d r x Big ltac:(lia) band_tags _ _ _ mg fr lo hi (lin3xz1_walk.slotE_of _ _ _ _ (lin3xz3_band.band_slot d r x i f H mg R0 R1)) (band_read1 mg R0 R1) R0 Lo Hi) as G. destruct fr;exact G.
Qed.
Theorem band_raised mg fr lo hi : lin3f56_lean.clearOK d r (S x) -> lin3exv_edge.spentMark d r (S x) -> lin3e716_turn.digitOK d r (S x) -> fr<>lin3f27_link.FV -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S (S x))+4<=limit P ->
 walkB mg P (fr,3) (lin3xz3_band.bandFront P y x,3) lo hi (rowGrow d r x (S (S x))) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) (S (S x)) (lin3xz3_band.bandSlot f d r x T)).
Proof.
 intros Cl Sp Dg Nf R0 R1 Lo Hi. pose proof H as (((Big & _) & _) & Pl & _ & Rd & X12 & _). destruct (Rd ltac:(lia)) as (_ & _ & Rp & _ & Li & _).
 exact (lin3xz1_walk.raised_walk d r x Big ltac:(lia) band_tags Pl Rp Li Cl Dg _ _ mg fr lo hi (lin3xz1_walk.slotE_of _ _ _ _ (lin3xz3_band.band_slot d r x i f H mg R0 R1)) Sp Nf R0 Lo Hi).
Qed.
End Band.

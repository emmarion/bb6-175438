(* lin3ze3_band (stage lin3ze3; written by work/lin3ze3/gen_band.py from lin3xz1_band): THE BAND'S SLOT READ BY THE CHILD (StepOKL, head digits 0 at KE and 1 at K1).
   lin3xz3_band.bandRow, any row, any floor f.   band_zero : from KE or KV (lin3xz3_band.band_reads at head 0);   band_read1 : from F1;   band_short : both, as lin3ya4_short0 asks them.  Exit front bandFront both times.
   No level, no cap, no test. *)
From L3 Require lin3ze2_child1 lin3ze2_read lin3ze2_deep lin3xz1_band lin3xz3_band lin3xz3_deep lin3xx3_fit lin3xx3_read lin3xv9_fall lin3e111_int lin3xe3_bottom lin3ya4_miss1 lin3e723_train lin3k_phi lin3b1_jump lin3e17_law lin3xw4_link lin3xw4b_link lin3e105_skel lin3f79_base.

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
Local Notation K1 := lin3e93_sweep.K1.
Section Band.
Variables (d:ldat) (r:Z) (x i f:nat).
Hypothesis H : lin3xz3_band.bandRow d r x i f.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Local Notation slotB back := (lin3xw4_visit.deepSlot back d y (lin3e729_caller.returnFields d r x)).
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation slotF1 := lin3ze2_child1.oneL.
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
 destruct (lin3ze2_deep.deep_read_slot1 P f (dh d) n y Rg Ch D4 X3 H2 J Nf Fo W Hs On mg g b q s R0 R1 Dr Q1 Q2 Fr) as (o & l & e & A & C & E).
 exists o,l,e. eexists. split;[exact A|]. split;[exact C|]. assert (Gr:1<=match b with None => 2*P+6 | Some _ => 4*P+13 end<=4*P+13) by (destruct b;lia). split;[lia|]. split;[lia|exact E].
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
 pose proof (fun q s=>lin3ze2_read.two_trains1 P f Fo q0 n g0 gs r0 g mg q s Fit Le ltac:(lia) ltac:(lia) ltac:(lia) Rf (lin3xv9_fall.mod4_two _ Rz Rm) Fg R0 R1) as Rd.
 unfold lin3xw4b_link.trainFront. intros q s Q1 Q2 Fr. destruct (Rd q s Q1 ltac:(lia) Fr) as (o & l & e & Run & Mg & D). destruct b as [gf|];rewrite <-Em.
 - destruct Fe as (_ & Rm1 & _ & Pb & Rb3). rewrite Rm1 in Mg.
   pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   destruct (lin3ya4_miss1.older_word 0 P ltac:(lia) ltac:(lia) gf (mg+1) (q+2*P+8) e Ch Pb Rb3 R1 ltac:(unfold Pnx in Q1;lia) ltac:(unfold lin3e723_train.wideEnough;lia) Mg) as (o2 & l2 & e2 & Run2 & M2 & D2).
   do 2 eexists. exists e2. eexists. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Run2)|]. split;[exact M2|]. split;[lia|]. split;[lia|]. intro Y. rewrite Sh,D,D2. reflexivity.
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

Theorem band_zero mg : rOK mg -> rOK (mg+1) -> lin3ze2_child1.zeroL P mg (lin3xz3_band.bandFront P y x) (lin3xz3_band.bandSlot f d r x).
Proof.
 intros R0 R1 q s Q1 Q2 Fr. destruct (lin3xz3_band.band_reads d r x i f H 0 mg ltac:(lia) R0 R1) as (gr & G1 & G0 & A).
 destruct (A q s Q1 ltac:(lia) Fr) as (o & l & e & B1 & B2 & B3). exists o,l,e,(q+gr). split;[exact B1|]. split;[|split;[lia|split;[lia|exact B3]]].
 destruct (lin3xz3_band.bandFront P y x);[contradiction B2|exact B2|exact B2].
Qed.
Theorem band_short mg : rOK mg -> rOK (mg+1) -> lin3ya4_short0.zeroReadX P (lin3xz3_band.bandFront P y x) (lin3xz3_band.bandSlot f d r x) mg /\ lin3ya4_short0.oneRead P (lin3xz3_band.bandFront P y x) (lin3xz3_band.bandSlot f d r x) mg.
Proof. intros R0 R1. split;[exact (lin3ze2_child1.zero_read _ _ _ _ (band_zero mg R0 R1))|exact (lin3ze2_child1.one_read _ _ _ _ (band_read1 mg R0 R1))]. Qed.
End Band.

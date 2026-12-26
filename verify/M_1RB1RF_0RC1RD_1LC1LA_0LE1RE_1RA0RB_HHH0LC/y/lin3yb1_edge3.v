(* lin3yb1_edge3 (stage lin3yb1), written by work/lin3yb1/gen_edge2.py: THE SWEEP OF THE LINE FROM A REFUSAL (atRefusalV), any foot of lin3yb1_mlaw.rootFootX.
   sweepV : lin3xs6_z_x11_step.sweepOK with the visit of the root already made.   edge_sweep : copy of lin3yb1_mlaw.line_sweepX.   No level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool Znumtheory Zpow_facts Lia.
From L3 Require lin3e9_unit lin3e227_upper lin3e257_measured lin3e259_index lin3e573_order lin3e584_row lin3e659_bound lin3e714_train lin3e716_iter lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3h94_tail lin3i22_rear lin3i39_rows lin3i42_link lin3i43_size lin3v05_band lin3v06_coarse lin3i48_shape lin3i49_form lin3ex6_open lin3e93_sweep lin3v05_end lin3v19_floor lin3v20_mid lin3v23_chain lin3v23_low lin3w03_size lin3xs6_z_w03_size lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3x03_mid lin3x03_tape lin3x07_site lin3xs6_z_x07_four lin3xs6_z_x07_short lin3xs6_z_x07_site lin3x10_leanroot lin3x11_line lin3x14_line lin3xs6_z_x14_line lin3x21_open lin3x31_empty lin3xs6_z_x31_line lin3x32_frame lin3x32_line lin3xb7_link lin3xs6_z_xb7_link lin3xg2_call lin3xs6_z_xg2_kind lin3xs8_lband lin3xs6_z_x14_guard lin3xe1_wire lin3ya0_width lin3ya0_z_xg2_level lin3xs6_z_ex6u_base lin3ya3_z_xs4_line lin3ya7_exit lin3ya7_step lin3ya7_roots.
From L3 Require lin3yb1_mlaw lin3yb1_mread lin3yb1_line lin3v06_coarse.
From L3 Require lin3e9_unit lin3e227_upper lin3e257_budget lin3e257_measured lin3e259_index lin3e38_fin lin3e395_band lin3e573_order lin3e570_row lin3e584_row lin3e594_prefix lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_head lin3e664_solid lin3e675_zero lin3e695_base lin3e707_token lin3e714_train lin3e716_iter lin3e725_tag lin3e729_slots lin3e735_plain lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h70_root lin3h92_meter lin3h95_root lin3h95_scale lin3h97_row lin3xs6_z_h97_link lin3i03_meter lin3i38_root lin3i42_end lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i43_root lin3xs6_z_i44_tape lin3i48_shape lin3i49_form lin3v13_scan lin3xs6_z_v13_link lin3v13_link lin3v20_mid lin3w03_size lin3xs6_z_w03_size lin3w09_root lin3xs6_z_x07_step lin3xs6_z_x11_rowm lin3x11_rowm lin3xs6_z_x11_step lin3xs6_z_x14_guard lin3x29_debris lin3xs6_z_x29_debris lin3xb7_link lin3xs6_z_xb7_link lin3xg2_call lin3ya0_z_xg2_sweep lin3x21_open lin3ex6_open lin3v05_end lin3xs6_z_x07_four lin3xs6_z_x07_short lin3xs6_z_x31_line lin3xs6_z_x14_line lin3ya0_z_exe_zline lin3i22_rear lin3v23_chain lin3v23_low lin3v19_floor lin3ya7_exit.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e221_loop lin3e223_place lin3ya7_exit.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation limit := lin3e714_train.limit.
Local Notation FV := lin3f27_link.FV.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
From L3 Require Import lin3ya7_step.
Local Notation slack := lin3yb1_mlaw.slack.
Definition sweepV (n CR:nat) (v0:lin3e257_budget.fields) (z:nat) (RowsP:list lin3f27_fold.rowD->Prop) : Prop :=
 let T:=dP (lin3e584_row.profile (level n) (S z)) in
 forall (FbN:N) ws l P0 zn (R:list run) (c:Q*tape),
 let wz:=ws++lin3i42_end.tieRows l zn in
 lin3x03_root.atRefusalV n CR v0 FbN ws (runsZ P0 zn R) c -> lin3i42_end.presentAll P0 l zn -> RowsP wz ->
 length wz=3+z /\ exists (dst:Q*tape) q' bb,c -[tm]->* dst /\ 2*T<=q'<=16*T /\ lin3xs6_z_i44_tape.atGM (lin3e395_band.initial_width (S n) FbN) (S n) (10+Z.of_nat (length wz)) (lin3f27_fold.liftP (length wz) (Pnx (upperP (level n))))
   (lin3f27_link.F1,bb) q' (runsZ (lin3f27_fold.liftP (length l) P0) (skipn (length l) zn) R) dst.
Theorem edge_sweep n z CR v0 h Br f L fr qe RowsP : level n=z+7 -> 2*(8*level n+64)<=CR -> CR<=L ->
 (valueAt (d0 n) (r0 n) L 0<=lin3e9_unit.AP (upn n))%Z ->
 h=lin3e259_index.markerAt 2 CR -> (forall X,Br X=lin3e729_slots.slotRuns (dP (d0 n)) v0 X) -> readyAt n CR h -> h<=CR/2+1 -> lin3e725_tag.pricesFit (d0 n) (r0 n) CR h -> lin3yb1_mlaw.rootFootX n CR h Br f -> lineExit n (S L) fr qe -> fr<>FV -> lin3yb1_mlaw.rowsKX n z CR (S L) qe f RowsP ->
 sweepV n CR v0 z RowsP.
Proof.
 intros Kz Big Late Zero Eh Eb RR Hh Tags Foot Ex Nf RK. assert (K:7<=level n) by (clear - Kz;lia).
 unfold sweepV. intros FbN ws l P0 zn R c CE Pz Rw.
 set (wz:=ws++lin3i42_end.tieRows l zn) in *. destruct (RK wz Rw) as (Len & (Fl & Lw & Hh1 & Hc) & bb & Lk). cbv zeta in Fl,Lw,Hh1. split;[exact Len|].
 set (gr:=rowGrow (d0 n) (r0 n) CR (S L)) in *. set (sl:=slack n) in *.
 pose proof (lin3w03_size.root_floor (level n) z) as Rf0.
 assert (Lo:Pnx (upn n)+39<=qe) by (revert Fl Rf0;generalize (topT n z) qe (Pnx (upn n));clear;intros;lia).
 assert (Hi:qe+sl+gr+3<=limit (upn n)) by (revert Hc;generalize qe gr sl (rowsGrow wz) (limit (upn n));clear;intros;lia).
 destruct (guard_any n CR h L K RR Tags Late Zero Big fr qe (qe+sl) Nf Lo Hi) as (Gd & Pos & Pf).
 assert (Sg:savedAt n CR h (S L)+1<=gr).
 { unfold savedAt,gr,lin3f27_link.rowGrow. replace (S L-CR) with (S (L-CR)) by (clear - Late;lia). cbn [lin3e716_iter.savedCount].
   change (dP (d0 n)) with (upn n). generalize (S (L-CR)*(upn n+3)). intro. clear. lia. }
 assert (Ref:refusedAt n CR h (Br (rowsRuns ws (runsZ P0 zn R))) FbN c) by (rewrite Eb,Eh;exact CE). set (c1:=c) in *.
 rewrite (lin3i42_end.tie_runs l P0 zn R Pz),<-lin3i42_end.runs_app in Ref. fold wz in Ref.
 destruct (Ex CR h _ RR Big Pos Pf ltac:(revert Lo;unfold upperP,Pnx;clear;intros;lia) ltac:(clear - Hi Sg;lia) FbN c1 Ref) as (mid & Run1 & At).
 set (X:=runsZ (lin3f27_fold.liftP (length l) P0) (skipn (length l) zn) R) in *.
 set (Qe:=fun e:lin3e93_sweep.sst=>exists q2,2*topT n z<=q2<=16*topT n z /\
   lin3xs6_z_i42_link.stateG (10+Z.of_nat (length wz)) (lin3f27_fold.liftP (length wz) (Pnx (upn n))) (F1,bb) q2 e).
 unfold rearAt in At.
 match type of At with lin3i03_meter.metAt _ _ _ (den ?B) _ =>
  assert (St:forall s,lin3xs6_z_h97_link.frontS 9 (upn n) fr (qe+savedAt n CR h (S L)) s -> exists ob len e,lin3i03_meter.StepM s ob len e /\ Qe e /\
    den B 0inf=ob (den X 0inf)) end.
 { intros s F.
   destruct (Foot (S L) fr qe (qe+sl) qe s ltac:(clear - Late;lia) Nf Gd (le_n _) (le_n _) F) as (o1 & l1 & e1 & q1 & Run2 & M1 & W1 & W1' & V1 & D1).
   fold gr sl in W1'.
   destruct (Lk q1 e1 ltac:(rewrite Len;clear - W1 W1' Fl;lia) M1) as (o2 & l2 & e2 & q2 & Run3 & M2 & W2 & W2' & V2 & D2).
   do 2 eexists. exists e2. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run2 Run3)|]. split.
   - exists q2. split;[|exact M2]. rewrite Len in W2,V2. revert Lw Hh1 W1 W1' V1 W2 W2' V2.
     generalize (topT n z) ((S L-CR)*(upn n+3)) (lin3i42_low.rowsLowG wz) (rowsGrow wz). clear. intros. lia.
   - cbv beta. rewrite D1,D2. reflexivity. }
 destruct (lin3i03_meter.met_step _ _ _ Qe _ (den X) mid St At) as (dst & Run & (e & W & G0 & t & (q2 & B1 & Fe) & Rp & Ec & Mt)).
 exists dst,q2,bb. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Run1) Run)|].
 split;[exact B1|]. exists e,W,G0,t. exact (conj Fe (conj Rp (conj Ec Mt))).
Qed.

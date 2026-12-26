(* lin3ya7_step, by hand (stage lin3ya7): ONE line step, with the stop as an exit (lin3ya7_exit.lineExit), the root as a law and the rows as links.
   guard_any : the root row's guard at ANY root whose dates are ready; one proof for ordinary, empty, lean, Low and High roots.  Only the price tags at the first turn are asked of the root.
   rootLaw n m CR h Br f : what a root kind has to give: dates, first tags, the way from the child call to the refusal, and the foot of the root row (slot or debris Br, front f above it).
   winOK : the sizes the stop needs.  rowsK : the rows as linkOK.
   line_sweep, line_step : the level step.  Nothing here names a stop kind, a root kind or a checker.  No level, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool Znumtheory Zpow_facts Lia.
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
Definition footConc n CR h (Br:list run->list run) (f:lin3i42_link.gfront) mm q s : Prop :=
 exists obj len e q',lin3i03_meter.StepM s obj len e /\ lin3xs6_z_i42_link.stateG 10 (Pnx (upn n)) f q' e /\
  q<=q'+1 /\ q'<=q+rowGrow (d0 n) (r0 n) CR mm /\ q+(mm-CR)*(upn n+3)<=q'+1 /\
  forall T,den (rearAfter (d0 n) (r0 n) CR h (mm-CR) (Br T)) 0inf=obj (den T 0inf).
(* the foot of the root row, below its passes *)
Definition rootFoot (n CR h:nat) (Br:list run->list run) (f:lin3i42_link.gfront) : Prop := forall mm fr lo hi q s,
 CR<mm -> fr<>FV -> lin3xs6_z_x11_rowm.rowGuardM 9 (d0 n) (r0 n) CR h mm (fr,3) lo hi -> lo<=q<=hi ->
 lin3xs6_z_h97_link.frontS 9 (upn n) fr (q+savedAt n CR h mm) s -> footConc n CR h Br f mm q s.
Definition rootLaw (n m CR h:nat) (Br:list run->list run) (f:lin3i42_link.gfront) : Prop :=
 readyAt n CR h /\ h<=CR/2+1 /\ lin3e725_tag.pricesFit (d0 n) (r0 n) CR h /\
 (forall FbN ws X c,lin3w09_root.callEnd n m FbN ws X c -> exists c1,c -[tm]->* c1 /\ refusedAt n CR h (Br (rowsRuns ws X)) FbN c1) /\
 rootFoot n CR h Br f.
Section Guard.
Variables (n CR h L:nat).
Local Notation ka := (level n).
Hypothesis K : 7<=ka.
Hypothesis RR : readyAt n CR h.
Hypothesis Tags : lin3e725_tag.pricesFit (d0 n) (r0 n) CR h.
Hypothesis Late : CR<=L.
Hypothesis Zero : (valueAt (d0 n) (r0 n) L 0<=lin3e9_unit.AP (upn n))%Z.
Hypothesis Big : 2*(8*ka+64)<=CR.
Local Transparent lin3e675_zero.fitsRow.
Lemma pl0 : lin3e725_tag.plainRow (d0 n) (r0 n).
Proof.
 split;[exact (proj1 (lin3h70_root.bottom_readyL true ka K))|]. split.
 - rewrite (lin3h95_root.root_size ka 3). apply Nat.mod_divide;[clear;lia|]. exists (PK ka+2). unfold Pnx. clear. lia.
 - intro x. rewrite (lin3h95_root.root_lam ka 3),(lin3h95_root.root_kap ka 3). exact (lin3e735_plain.tier_residue ka 0 K x).
Qed.
Lemma pos_last : 0<wideMarker (d0 n) (r0 n) L.
Proof. apply lin3i43_root.pos_wide;[clear - Late Big;lia|exact Zero]. Qed.
Lemma pos_all a : a<=L-CR -> 0<wideMarker (d0 n) (r0 n) (CR+a).
Proof.
 intro Le. destruct RR as (_ & Keep & _). destruct (lin3h70_root.bottom_readyL true ka K) as [V A]. pose proof pos_last as Pq.
 destruct (Keep a) as (_ & _ & Fo & _).
 pose proof (proj2 (lin3e663_drift.drift (d0 n) (r0 n) (CR+a) 0 (L-(CR+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I0.
 replace (CR+a+(L-(CR+a))) with L in I0 by (clear - Le Late;lia). clear - I0 Pq. lia.
Qed.
Theorem layers_any : lin3v13_scan.guardsV (d0 n) (r0 n) CR h (S (L-CR)).
Proof.
 destruct RR as (_ & Keep & _). destruct (lin3h70_root.bottom_readyL true ka K) as [V A].
 intros a J. cbv zeta.
 split;[exact (pos_all a ltac:(clear - J;lia))|]. split;[exact (Keep a)|]. split.
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + rewrite Nat.add_0_r. exact Tags.
   + rewrite Nat.add_succ_r. exact (lin3e725_tag.emitted_tags (d0 n) (r0 n) (CR+a) pl0).
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (Keep 0) as (_ & Fit & _). cbn [lin3e716_iter.savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,lin3e664_head.pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker (d0 n) (r0 n) CR) h) as [Lt|Ge];[left;exact Lt|right].
     split;[apply Nat.le_antisymm;assumption|exact Y].
   + left. left. destruct (Keep a) as (_ & _ & Fo & _).
     pose proof (proj2 (lin3e663_drift.next_bar (d0 n) (r0 n) (CR+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (lin3e663_rate.retreat 0) with 17 in Dn. pose proof (pos_all (S a) ltac:(clear - J;lia)) as Z.
     rewrite (Nat.add_succ_r CR a) in Z |- *. clear - Dn Z. lia.
Qed.
Lemma saved_last : savedAt n CR h (S L)=wideMarker (d0 n) (r0 n) L.
Proof. exact (saved_next n CR h L Late). Qed.
Theorem guard_any (fr:lin3f27_link.front) lo hi : fr<>FV -> Pnx (upn n)+39<=lo -> hi+rowGrow (d0 n) (r0 n) CR (S L)+3<=limit (upn n) ->
 lin3xs6_z_x11_rowm.rowGuardM 9 (d0 n) (r0 n) CR h (S L) (fr,3) lo hi /\ 0<savedAt n CR h (S L) /\ lin3e725_tag.pricesFit (d0 n) (r0 n) (S L) (savedAt n CR h (S L)).
Proof.
 intros Nf Lo Hi. pose proof layers_any as Sw. pose proof pos_last as Pq. pose proof saved_last as Sv. unfold savedAt in Sv.
 assert (Et:S L-CR=S (L-CR)) by (clear - Late;lia).
 assert (Ok:lin3h97_row.rowOK (d0 n) (r0 n) CR).
 { destruct (lin3h95_scale.root_lean (d0 n) (r0 n) ka CR K (lin3h95_root.root_sizeL ka 3) (lin3h95_root.root_lam ka 3)
     (lin3h95_root.root_kap ka 3) pl0 (proj2 (lin3h70_root.bottom_readyL true ka K)) Big) as (_ & HA & HB & HC).
   split;[|exact (conj (lin3e695_base.root_lined ka K) (conj HA (conj HB HC)))]. exact (big_up n K). }
 split;[|rewrite saved_last;split;[exact Pq|exact (lin3e725_tag.emitted_tags (d0 n) (r0 n) L pl0)]].
 unfold lin3xs6_z_x11_rowm.rowGuardM. cbv zeta. rewrite Sv. rewrite Et.
 split;[unfold lin3xs6_z_f10_guard.rOK;clear;lia|]. split;[unfold lin3xs6_z_f10_guard.rOK;clear;lia|].
 split;[exact (proj1 Ok)|]. split;[intros _;exact Ok|]. split;[exact Sw|].
 split;[exact (lin3e725_tag.emitted_tags (d0 n) (r0 n) L pl0)|].
 split;[destruct (wideMarker (d0 n) (r0 n) L);[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker (d0 n) (r0 n) L)=(fr,3)).
 { destruct (wideMarker (d0 n) (r0 n) L);[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Lo|exact Hi].
Qed.
End Guard.
(* the two feet *)
Theorem foot_slot n CR h v : h<=CR/2+1 -> lin3i42_link.botOKG (upn n) (FE,3) v -> rootFoot n CR h (lin3e729_slots.slotRuns (upn n) v) (lin3i42_link.botG (FE,3) v).
Proof.
 intros Hh Sl mm fr lo hi q s Um Nf G Q F.
 assert (Gv:lin3xs6_z_v13_link.rowGuardV 9 (d0 n) (r0 n) CR h mm v (fr,3) lo hi).
 { destruct G as (R0 & R1 & L & Ok & Gd & Pf & Ga & Gb & Lo & Hi). unfold lin3xs6_z_v13_link.rowGuardV. cbv zeta.
   split;[exact R0|]. split;[exact R1|]. split;[exact L|]. split;[exact Ok|]. split;[exact Gd|]. split;[exact Pf|]. split;[exact Ga|]. split;[exact Gb|].
   split;[|exact (conj Lo Hi)]. remember (mm-CR) as t eqn:Et. destruct t as [|t];[exfalso;clear - Et Um;lia|exact Sl]. }
 exact (lin3xs6_z_v13_link.row_afterV_lo 9 (d0 n) (r0 n) CR h mm v fr lo hi q s Gv Um Hh Q Nf F).
Qed.
Theorem foot_lean n CR h A Y : 7<=level n -> h<=CR/2+1 -> lin3x29_debris.leanOK (upn n) A Y -> rootFoot n CR h (lin3x29_debris.leanRear (upn n) A Y) (FV,lin3e105_skel.rN Y).
Proof.
 intros K Hh Dg mm fr lo hi q s Um Nf G Q F.
 assert (B:129<=upn n).
 { pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(clear - K;lia))) as S1. revert S1. unfold upperP,Pnx,PK. generalize (P0K (level n)). clear. intros. lia. }
 exact (lin3xs6_z_x29_debris.row_afterL 9 (d0 n) (r0 n) CR h mm A Y fr lo hi q s G B Dg Um Hh Q Nf F).
Qed.
(* the sizes a stop needs: g = growth of the rows and of the root row *)
Definition winOK (n z CR mm qe g:nat) : Prop := let T:=topT n z in
 Z.to_nat (13+Z.of_nat z-536870912)+(T+39+(2*(3+z)+1))<=qe /\ 2*T+(2*(3+z)+1)<=qe+(mm-CR)*(upn n+3) /\ qe+g<=16*T /\ qe+g+16<=limit (upn n).
Definition rowsK (n z CR mm qe:nat) (f:lin3i42_link.gfront) (RowsP:list lin3f27_fold.rowD->Prop) : Prop := forall wz,RowsP wz ->
 length wz=3+z /\ winOK n z CR mm qe (rowsGrow wz+rowGrow (d0 n) (r0 n) CR mm) /\
 exists bb,lin3xs6_z_xb7_link.linkOK 10 (Pnx (upn n)) f (F1,bb) (qe-(2*(3+z)+1)) (qe+rowGrow (d0 n) (r0 n) CR mm) wz.
(* paid rows are links *)
Theorem rows_paid n z CR mm qe f0 fs bb ws : level n=z+7 -> length ws=3+z -> winOK n z CR mm qe (rowsGrow ws+rowGrow (d0 n) (r0 n) CR mm) ->
 lin3xs6_z_w03_size.rowsAll2 10 (Pnx (upn n)) f0 ws fs -> List.last fs f0=(F1,bb) ->
 lin3xs6_z_xb7_link.linkOK 10 (Pnx (upn n)) f0 (F1,bb) (qe-(2*(3+z)+1)) (qe+rowGrow (d0 n) (r0 n) CR mm) ws.
Proof.
 intros K Len (Fl & _ & _ & Hc) Free Last. cbv zeta in Fl.
 assert (Lo:Z.to_nat (10+Z.of_nat (length ws)-536870912)+(lin3f27_fold.liftP (length ws) (Pnx (upn n))+39)<=qe-(2*(3+z)+1)).
 { rewrite Len,(lin3i48_shape.scale_top (level n) z). revert Fl. generalize (topT n z) qe. clear. intros. lia. }
 assert (Hi:qe+rowGrow (d0 n) (r0 n) CR mm+rowsGrow ws+4<=limit (Pnx (upn n))).
 { pose proof (lin3i49_form.limit_mono (upn n) (Pnx (upn n)) ltac:(clear;unfold Pnx;generalize (upn n);intro;lia)) as Lm. revert Hc Lm.
   generalize qe (limit (upn n)) (limit (Pnx (upn n))) (rowsGrow ws) (rowGrow (d0 n) (r0 n) CR mm). clear. intros. lia. }
 destruct (lin3xs6_z_x14_guard.rows_all_two ws fs 10 (Pnx (upn n)) f0 _ _ Free Lo Hi) as (Ro & Rf).
 pose proof (lin3xs6_z_xb7_link.link_rows _ _ _ _ _ _ Ro) as H. rewrite Rf,Last in H. exact H.
Qed.
Theorem line_sweep n m z CR h Br f L fr qe RowsP : level n=z+7 -> 2*(8*level n+64)<=CR -> CR<=L ->
 (valueAt (d0 n) (r0 n) L 0<=lin3e9_unit.AP (upn n))%Z ->
 rootLaw n m CR h Br f -> lineExit n (S L) fr qe -> fr<>FV -> rowsK n z CR (S L) qe f RowsP ->
 lin3xs6_z_x11_step.sweepOK n m z RowsP.
Proof.
 intros Kz Big Late Zero (RR & Hh & Tags & Way & Foot) Ex Nf RK. assert (K:7<=level n) by (clear - Kz;lia).
 unfold lin3xs6_z_x11_step.sweepOK. intros FbN ws l P0 zn R c CE Pz Rw.
 set (wz:=ws++lin3i42_end.tieRows l zn) in *. destruct (RK wz Rw) as (Len & (Fl & Lw & Hh1 & Hc) & bb & Lk). cbv zeta in Fl,Lw,Hh1. split;[exact Len|].
 set (gr:=rowGrow (d0 n) (r0 n) CR (S L)) in *.
 pose proof (lin3w03_size.root_floor (level n) z) as Rf0.
 assert (Lo:Pnx (upn n)+39<=qe) by (revert Fl Rf0;generalize (topT n z) qe (Pnx (upn n));clear;intros;lia).
 assert (Hi:qe+gr+3<=limit (upn n)) by (revert Hc;generalize qe gr (rowsGrow wz) (limit (upn n));clear;intros;lia).
 destruct (guard_any n CR h L K RR Tags Late Zero Big fr qe qe Nf Lo Hi) as (Gd & Pos & Pf).
 assert (Sg:savedAt n CR h (S L)+1<=gr).
 { unfold savedAt,gr,lin3f27_link.rowGrow. replace (S L-CR) with (S (L-CR)) by (clear - Late;lia). cbn [lin3e716_iter.savedCount].
   change (dP (d0 n)) with (upn n). generalize (S (L-CR)*(upn n+3)). intro. clear. lia. }
 destruct (Way FbN ws (runsZ P0 zn R) c CE) as (c1 & Run0 & Ref).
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
   destruct (Foot (S L) fr qe qe qe s ltac:(clear - Late;lia) Nf Gd ltac:(clear;lia) F) as (o1 & l1 & e1 & q1 & Run2 & M1 & W1 & W1' & V1 & D1).
   fold gr in W1'.
   destruct (Lk q1 e1 ltac:(rewrite Len;clear - W1 W1' Fl;lia) M1) as (o2 & l2 & e2 & q2 & Run3 & M2 & W2 & W2' & V2 & D2).
   do 2 eexists. exists e2. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run2 Run3)|]. split.
   - exists q2. split;[|exact M2]. rewrite Len in W2,V2. revert Lw Hh1 W1 W1' V1 W2 W2' V2.
     generalize (topT n z) ((S L-CR)*(upn n+3)) (lin3i42_low.rowsLowG wz) (rowsGrow wz). clear. intros. lia.
   - cbv beta. rewrite D1,D2. reflexivity. }
 destruct (lin3i03_meter.met_step _ _ _ Qe _ (den X) mid St At) as (dst & Run & (e & W & G0 & t & (q2 & B1 & Fe) & Rp & Ec & Mt)).
 exists dst,q2,bb. split;[exact (evstep_trans _ _ _ _ Run0 (evstep_trans _ _ _ _ (progress_evstep _ _ _ Run1) Run))|].
 split;[exact B1|]. exists e,W,G0,t. exact (conj Fe (conj Rp (conj Ec Mt))).
Qed.
(* the sizes of the three stops, from the sizes the tests already give *)
Local Notation QLn n := (lastTurnL (level n)).
Theorem win_pass n z CR qe ws : level n=z+7 -> lin3xs6_z_x31_line.sizesFull n z CR -> lin3xs6_z_x07_short.qeShort n<=qe<=lin3xs6_z_x07_short.qeShort n+8 ->
 rowsGrow ws+rowGrow (d0 n) (r0 n) CR (S (QLn n))<=8*topT n z -> winOK n z CR (S (QLn n)) qe (rowsGrow ws+rowGrow (d0 n) (r0 n) CR (S (QLn n))).
Proof.
 intros K N E G. destruct (lin3xs6_z_x31_line.high_full n z CR qe ws K N G E) as (A & B).
 exact (conj (lin3xs6_z_x31_line.floor_full n z CR qe ws K N G E) (conj (lin3xs6_z_x31_line.low_full n z CR qe ws K N G E) (conj A B))).
Qed.
Theorem win_late n z CR ws : level n=z+7 -> lin3xs6_z_x14_line.sizesLift n z CR ->
 rowsGrow ws+rowGrow (d0 n) (r0 n) CR (S (S (QLn n)))<=8*topT n z -> winOK n z CR (S (S (QLn n))) (lin3xs6_z_x07_four.qeLift n) (rowsGrow ws+rowGrow (d0 n) (r0 n) CR (S (S (QLn n)))).
Proof.
 intros K N G. destruct (lin3xs6_z_x14_line.high_lift n z CR ws K N G) as (A & B).
 exact (conj (lin3xs6_z_x14_line.floor_lift n z CR ws K N G) (conj (lin3xs6_z_x14_line.low_lift n z CR ws K N G) (conj A B))).
Qed.
Theorem win_gone n z CR ws : level n=z+7 -> CR<QLn n -> lin3xs6_z_x14_line.sizesLift n z CR ->
 rowsGrow ws+rowGrow (d0 n) (r0 n) CR (S (QLn n))+(upn n+3)<=8*topT n z ->
 winOK n z CR (S (QLn n)) (lin3xs6_z_x07_four.qeLift n+upn n+3) (rowsGrow ws+rowGrow (d0 n) (r0 n) CR (S (QLn n))).
Proof.
 intros K Lt N G. destruct (lin3ya0_z_exe_zline.high0 n z CR ws K N Lt G) as (A & B).
 exact (conj (lin3ya0_z_exe_zline.floor0 n z CR ws K N Lt G) (conj (lin3ya0_z_exe_zline.low0 n z CR ws K N Lt G) (conj A B))).
Qed.
(* THE LINE STEP *)
Theorem line_step lowa lowb n0 z hh rc cb m j lc lt qs hc P g ws CR h Br f L fr qe (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z ->
 lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 9<=S k<=S k -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert (S k) j -> lin3ex6_open.openReady (S k) ->
 lin3xg2_call.midOrbitG (S n) m j lc lt qs hc P g ws ->
 2*(8*S k+64)<=CR -> CR<=L -> (valueAt (d0 (S n)) (r0 (S n)) L 0<=lin3e9_unit.AP (upn (S n)))%Z ->
 rootLaw (S n) m CR h Br f -> lineExit (S n) (S L) fr qe -> fr<>FV -> rowsK (S n) (S z) CR (S L) qe f (lin3v20_mid.midRows lt qs ws) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n) (S (S z)) false (lin3v05_end.Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k Ek K4 Z1 Zc Hand K17 J Cert Lf Orb Big Late Zero RL Ex Nf RK Start Run Out.
 refine (lin3ya0_z_xg2_sweep.pair_step_lowS lowa lowb n0 z hh rc cb m j lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Hand K17 J Cert Lf Orb _ Start Run Out).
 refine (line_sweep (S n) m (S z) CR h Br f L fr qe _ _ Big Late Zero RL Ex Nf RK).
 change (level (S n)) with (S k). clear - Ek. lia.
Qed.

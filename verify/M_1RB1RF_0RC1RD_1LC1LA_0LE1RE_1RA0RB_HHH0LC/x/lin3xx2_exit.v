(* lin3xx2_exit (stage lin3xx2, by hand): A LATE LINE STOP WHOSE LAST VISIT FINDS MARKER 0 OF THE ROOT ROW IN THE LEAN RANGE, AP < x0 < toll (level 353): THE CLIMBER LEANS, AND THE LINE REGISTER READS THE LEANED UNIT AND THE KEPT MARKERS BEHIND IT.
   It is a lineExit, at the same visit, with the same front and the same size as the spent ending: mm = S QL, front FE, qe = qeLift + up + 3.  No debris: the whole rear of the older visits stands behind, untouched.
   train_c    : the six gaps of a leaned unit read from ANY residue of the register (lin3xs6_z_e727_middle.short_train starts from residue 3)
   lean_zero  : a leaned marker 0 with at least one kept marker behind it, read by the line register (twin of lin3xs6_z_x92_scan.paid_zero)
   saved_two  : at the last turn more than one marker is kept (x0 < toll)
   exit_lean  : latePass, AP < x0 < toll : lineExit n (S QL) FE (qeLift n+up+3)
   keep_last  : the canKeep of the date S QL holds in the lean range (it is implied by the kept markers of QL; nothing is lost one step earlier)
   No level, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e9_inv lin3e663_drift lin3e675_zero lin3h15_e504_class lin3h15_base lin3h05_origin lin3x92_cap lin3h78_wide lin3e38_sz lin3e665_align lin3e717_cap lin3xw5_facts lin3xw5_cover lin3e653_find lin3e108_l1 lin3e331_unit lin3e331_unit lin3e695_drop lin3xs6_z_e727_middle lin3ya7_exit lin3f56_lean lin3h95_scale lin3xb4_cap lin3h97_row lin3h70_root lin3h92_meter.
From L3 Require lin3b2_rle lin3e20_zone lin3e223_place lin3e227_upper lin3e331_unit lin3e525_tick lin3e573_order lin3e594_prefix lin3e659_bound lin3e714_train lin3e716_iter lin3e716_rear lin3e717_paid lin3e718_object lin3e725_tag lin3e727_six lin3xs6_z_e727_six lin3xs6_z_e727_object lin3e93_sweep lin3f26_generic lin3f27_link lin3xs6_z_h97_link lin3i03_meter lin3i42_link lin3r_rules lin3v11_tierows lin3x92_scan lin3xs6_z_x92_scan.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e17_val lin3e41_tow lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e714_train lin3xs6_z_e714_train lin3e716_rear lin3e717_paid lin3e718_object lin3e594_prefix lin3e716_iter lin3e725_tag lin3xs6_z_e727_six lin3xs6_z_e727_object lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3h97_link lin3xs6_z_h97_link lin3i42_link lin3xs6_z_i42_link lin3i03_meter lin3v11_tierows lin3xs6_z_v11_tierows lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque valueAt wideMarker p4 lin3e111_marg.BQ.
Local Notation funding := lin3xs6_z_e727_six.funding.
Local Notation leanGs := lin3e108_l1.leanGs.
Local Notation BQ := lin3e111_marg.BQ.
Lemma train_c r f P p q b s t : let j:=P-p-1 in
 (1<=r)%Z -> 128<=P -> 1<=p<P -> 64<=q -> q+P+2<=limit P -> funding r f P q b s ->
 (4<=Z.of_N (t-2)%N<=64*p4 P)%Z -> (BQ (S (S q+j))<=Z.of_N (sixGap p))%Z ->
 exists d,vtrain s ((sixGap P::leanGs p j t)++dtsN p)=Some d /\ funding r f P (q+P+2) 2 d.
Proof.
 intros j R0 L J Q U F B G.
 destruct (lin3xs6_z_x92_scan.start_six_c r f P q b s R0 L ltac:(lia) F) as (a & E & D).
 assert (H:Forall (fun i=>p+i<=P) (rev (seq 1 j))).
 { apply Forall_forall. intros i I. apply in_rev in I. apply in_seq in I. unfold j in *. lia. }
 assert (A:length (rev (seq 1 j))=j) by now rewrite length_rev,length_seq.
 destruct (lin3xs6_z_e727_six.run_sixes r f P p _ R0 L H (S q) a ltac:(lia) ltac:(unfold j in *;lia) D) as (b0 & X & Y). rewrite A in Y.
 destruct (lin3xs6_z_e727_middle.splice_pair r f P p (S q+j) b0 (t-2)%N R0 L ltac:(lia) ltac:(lia) ltac:(unfold j in *;lia) Y B G) as (c & Z0 & R).
 destruct (scale_six r P (lin3e727_six.initialK f) (lin3e727_six.initialH f) p ltac:(lia) L (lin3e727_six.activeK f) ltac:(lia)
   (S q+j+2) c ltac:(lia) ltac:(unfold j in *;lia) R) as (d & M & N0).
 exists d. split.
 - rewrite lin3e331_unit.lean_fast. unfold lin3e331_unit.fast_lean. cbn [app vtrain]. rewrite E,<-app_assoc,vtrain_app,X.
   rewrite vtrain_app. unfold sixGap in Z0. rewrite Z0. exact M.
 - replace (q+P+2) with (S q+j+2+p) by (unfold j;lia). exact N0.
Qed.
Theorem lean_zero d r u0 mg f u m q b s :
 let P:=dP d in let x:=valueAt d r u 0 in
 lin3h97_row.rowOK d r u0 -> u0<=u -> (1<=mg)%Z -> wideMarker d r u=0 -> 1<m -> pricesFit d r u m -> (x mod lin3e9_inv.mZ (dh d)=dc d)%Z ->
 64<=q -> q+P+4+m<=limit P -> (lin3e9_unit.AP P<x<tollL P)%Z -> funding mg f P q b s ->
 exists obj len e,StepM s obj len e /\ funding mg false P (q+P+3+m) 3 e /\ forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros P x (L & Li & _ & Hmid & Hend) U R H0 M0 G Dg Q V E A. fold P in L.
 pose proof (proj2 (lin3e695_drop.aligned_drop d x Li Dg E)) as D. fold P in D. set (p:=lin3e678_scale.dropScale (dcl d) (lin3e108_end.UKg P-x)) in *.
 destruct (lin3f26_generic.row_remaining d r u m 1 G) as [Len T]. set (hs:=skipn 1 (passGaps d r u m)) in *.
 set (j:=P-p-1). assert (F:1<=p<P) by exact (proj1 D).
 pose proof (Hmid u (S (S q+j)) p) as G1. cbv zeta in G1. rewrite H0 in G1. fold P x in G1. specialize (G1 U ltac:(unfold j;lia) (proj2 E) D).
 pose proof (Hend u (q+P+2)) as G2. cbv zeta in G2. rewrite H0 in G2. fold P x in G2. destruct (G2 U ltac:(lia) E) as [Z0 Out].
 set (t:=Z.to_N (3*(tollL P-x)+14)).
 assert (Z1:(4<=Z.of_N (t-2)%N<=64*p4 P)%Z) by (unfold t;lia).
 destruct (train_c mg f P p q b s t R L F Q ltac:(lia) A Z1 G1) as (a & Tr & Fa).
 destruct (lin3xs6_z_e727_object.close_unit mg f P (q+P+2) a s _ _ hs R L ltac:(lia) ltac:(lia) ltac:(lia) T Tr Fa Out) as (u' & e & O & Rr & Me).
 pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (trainM_ok _ _ _ Rr)) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split.
 - replace (q+P+3+m) with (q+P+2+2+length hs) by lia. exact Me.
 - intro B. unfold putRear. rewrite H0. fold x P. rewrite (proj2 (Z.leb_gt _ _) (proj2 E)). unfold leanRear,remainderAt. fold hs.
   match goal with |- den ?X _ = _ => change X with (trailRuns (sixGap P::leanGs p j t) (runsA p (Some (Z.to_N (Z.of_N (lin3e657_gap.gapAt d r u 0)-4*(tollL P-x)-12))) (trailRuns hs B))) end.
   rewrite (view_unit _ p _ (trailRuns hs B) ltac:(lia)),lin3e20_zone.trailRuns_den,lin3e331_unit.markers. reflexivity.
Qed.
Section Exit.
Variable n : nat.
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation QL := (lin3h92_meter.lastTurnL (level n)).
Local Notation d0 := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation savedAt := (lin3ya7_exit.savedAt n).
Local Notation rearAt := (lin3ya7_exit.rearAt n).
Local Notation qeLift := (lin3xs6_z_x07_four.qeLift n).
Local Notation x0 := (valueAt d0 r0 (S QL) 0).
Hypothesis K9 : 9<=ka.
Lemma K7' : 7<=ka. Proof. clear - K9. lia. Qed.
Theorem saved_two : (x0<tollL up)%Z -> 1<wideMarker d0 r0 QL.
Proof.
 intro Top. pose proof (lin3xw5_facts.turn_late ka ltac:(clear - K9;lia)) as TL. pose proof (lin3xw5_facts.kept_at_last ka K9) as Kp. unfold lin3xw5_facts.mark0 in Kp.
 destruct (lin3h70_root.bottom_readyL true ka K7') as [V Rp]. pose proof (proj1 V) as D. pose proof (lin3xb4_cap.plain_rootL ka K7') as Pl.
 pose proof (lin3e665_align.aged_mark d0 r0 QL 0 D (Nat.le_0_l _)) as Ag. pose proof (lin3e717_cap.mark_across d0 r0 QL 0 D ltac:(clear - TL;lia)) as Ac.
 pose proof (lin3f56_lean.old_value d0 r0 QL 0 Pl Rp ltac:(clear - TL;lia)) as Ov.
 destruct Rp as (La & Kp0 & _). pose proof (proj1 (proj2 V)) as Sz. pose proof (lin3h78_wide.ap_form _ Sz) as Fa. pose proof (lin3h78_wide.toll_form _ Sz) as Ft. pose proof (lin3e38_sz.n_A _ Sz) as Na.
 change (dP d0) with up in *.
 assert (V1:(valueAt d0 r0 QL 1<=lin3e9_unit.AP up)%Z).
 { pose proof (proj1 Sz) as Pb. change (dP d0) with up in Pb. assert (M:(16*valueAt d0 r0 QL 0<=dlam d0*valueAt d0 r0 QL 0)%Z) by (apply Z.mul_le_mono_nonneg_r;[clear - Ov;lia|exact La]).
   revert M Ag. generalize (dlam d0*valueAt d0 r0 QL 0)%Z. intros. clear - M Ag Top Ac Ov Kp0 Fa Ft Na Pb. lia. }
 Local Transparent wideMarker. unfold wideMarker. Local Opaque wideMarker.
 match goal with |- 1<lin3e653_find.boundary_at ?ok ?m => pose proof (lin3e653_find.boundary_spec ok m) as (B & E & _);set (b:=lin3e653_find.boundary_at ok m) in *;assert (M:2<=m) by (apply Nat.div_le_lower_bound;[discriminate|clear - TL;lia]) end.
 destruct E as [E|E];[clear - E M;lia|]. cbv beta in E. apply Z.leb_gt in E. change (dP d0) with up in E.
 destruct b as [|[|b]];[exfalso;clear - E Kp;lia|exfalso;clear - E V1;lia|clear;lia].
Qed.
(* the lean range does not break readyAt's premise at the date S QL: the keep holds there for whatever was kept at QL *)
Theorem keep_last : (lin3e9_unit.AP up<x0<tollL up)%Z -> lin3e716_iter.canKeep d0 r0 (S QL) (wideMarker d0 r0 QL).
Proof.
 intros (Hi & Top). pose proof (lin3xw5_facts.turn_late ka ltac:(clear - K9;lia)) as TL. pose proof (saved_two Top) as Two.
 assert (J0:wideMarker d0 r0 (S QL)=0) by (apply lin3x92_cap.marker_gone;exact Hi).
 split;[|split;[|split;[|split]]].
 - pose proof (proj1 (lin3e653_find.boundary_spec (fun i=>(valueAt d0 r0 QL i<=?lin3e9_unit.AP (dP d0))%Z) (QL/2))) as B.
   change (wideMarker d0 r0 QL<=QL/2) in B. pose proof (Nat.Div0.mul_div_le QL 2). clear - B H. lia.
 - unfold lin3e675_zero.fitsRow. rewrite J0. left. clear - Two. lia.
 - unfold lin3e663_drift.forced. rewrite J0. exact Hi.
 - unfold lin3e716_turn.digitOK. rewrite J0. assert (FdS:@lin3h15_base.first_date true ka+1<=S (S QL)) by (pose proof (lin3xw5_facts.date_line ka ltac:(clear - K9;lia)) as Fd;change (@lin3h15_base.first_date true ka) with (lin3h05_origin.first_dateO true ka);clear - Fd;lia).
   rewrite lin3h70_root.bottom_priceL by (clear - K9;lia).
   exact (proj2 (@lin3h15_e504_class.marker_class true ka (S (S QL)) 0 ltac:(clear - K9;lia) ltac:(clear - K9 TL;lia)) FdS).
 - intros i I. exfalso. rewrite J0 in I. clear - I. lia.
Qed.
Theorem exit_lean : lin3ya7_exit.latePass n -> (lin3e9_unit.AP up<x0<tollL up)%Z -> lin3ya7_exit.lineExit n (S QL) lin3f27_link.FE (qeLift+up+3).
Proof.
 intros LP E CR h B RR Big Pos Pf Q0 Lm FbN c H. pose proof K7' as K7. destruct (lin3ya7_exit.late_enter n K7 CR h B LP RR FbN c H) as (mid & c' & Run1 & Q64 & Et).
 pose proof (proj2 (proj2 RR)) as Late. pose proof (lin3xb4_cap.plain_rootL ka K7) as Pl. pose proof (lin3xw5_facts.turn_late ka ltac:(clear - K9;lia)) as TL.
 assert (J0:wideMarker d0 r0 (S QL)=0) by (apply lin3x92_cap.marker_gone;exact (proj1 E)).
 set (z:=savedAt CR h (S QL)) in *.
 assert (Z2:1<z) by (unfold z;rewrite (lin3ya7_exit.saved_next n CR h QL) by (clear - Late;lia);exact (saved_two (proj2 E))).
 destruct (lin3h70_root.bottom_readyL true ka K7) as [V Rap].
 destruct (lin3h95_scale.root_lean d0 r0 ka CR K7 eq_refl eq_refl eq_refl Pl Rap Big) as (Cl & Hp & Hm & He).
 assert (Ok:lin3h97_row.rowOK d0 r0 CR).
 { split;[exact (lin3ya7_exit.big_up n K7)|]. split;[exact (lin3e695_base.root_lined ka K7)|]. exact (conj Hp (conj Hm He)). }
 pose proof (proj1 (proj2 RR) (S QL-CR)) as (_ & _ & _ & Dg & _). replace (CR+(S QL-CR)) with (S QL) in Dg by (clear - Late;lia).
 unfold lin3e716_turn.digitOK in Dg. rewrite J0 in Dg.
 rewrite (lin3ya7_exit.saved_next n CR h (S QL)),J0,lin3ya7_exit.gaps_none in Et by (clear - Late;lia).
 unfold lin3xs6_z_i44_pass.enteredM in Et. cbn [trailRuns] in Et.
 assert (Ez:rearAt CR h (S (S QL)) B=putRear d0 r0 (S QL) z (rearAt CR h (S QL) B)).
 { unfold lin3ya7_exit.rearAt,z,lin3ya7_exit.savedAt. replace (S (S QL)-CR) with (S (S QL-CR)) by (clear - Late;lia).
   cbn [lin3e716_iter.rearAfter]. replace (CR+(S QL-CR)) with (S QL) by (clear - Late;lia). reflexivity. }
 rewrite Ez in Et. set (Rb:=rearAt CR h (S QL) B) in *.
 set (fb:=Nat.even (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S (lin3h05_origin.pairsO true QL))))))) in *.
 assert (St:forall s,lin3xs6_z_i39_walk.entryR 9 (p4 (upperP (S (S n)+2))) fb qeLift c' s ->
   exists o len e,lin3i03_meter.StepM s o len e /\ lin3xs6_z_h97_link.frontS 9 up lin3f27_link.FE (qeLift+up+3+z) e /\ den (putRear d0 r0 (S QL) z Rb) 0inf=o (den Rb 0inf)).
 { intros s Es.
   assert (F0:funding 9 fb up qeLift c' s).
   { unfold lin3xs6_z_e727_six.funding. unfold lin3xs6_z_i39_walk.entryR in Es. change (upperP (S (S n)+2)) with up in Es. destruct fb;exact Es. }
   destruct (lean_zero d0 r0 CR 9 fb (S QL) z qeLift c' s Ok ltac:(clear - Late;lia) ltac:(clear;lia) J0 Z2 Pf Dg Q64 ltac:(change (dP d0) with up;clear - Lm;lia) E F0) as (o0 & l0 & e0 & Run0 & M0 & D0).
   exists o0,l0,e0. split;[exact Run0|]. split;[|exact (D0 _)].
   change (dP d0) with up in M0. unfold lin3xs6_z_h97_link.frontS. unfold lin3xs6_z_e727_six.funding in M0. exact M0. }
 destruct (lin3i03_meter.met_step _ _ _ _ _ _ mid St Et) as (dst & Run4 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run4)|exact At].
Qed.
End Exit.

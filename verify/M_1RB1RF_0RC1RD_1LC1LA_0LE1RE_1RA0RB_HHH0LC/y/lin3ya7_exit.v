(* lin3ya7_exit, by hand (stage lin3ya7): THE LINE STOP AS ONE STATEMENT ABOUT THE LEVEL, free of the root.
   lineExit n mm fr qe: from the refusal at the last turn, over ANY root whose dates are ready (readyAt: root date CR, first marker h) and over ANY word B behind the root row,
   the machine meets the root row at visit mm with front fr and register size qe.  Nothing in it names a root record, a root kind or the rows.
   exit_pass : a passF stop (CrossOne .. MergeTwo) : mm = S QL.
   latePass n : the stop's own part when the last visit comes one turn later; late_lift (fourLift: Wide and Lift), late_full (the whole merge, 75/11 < R <= 160).
   exit_late : latePass, marker 0 still saved   : mm = S (S QL), qe = qeLift.
   exit_gone : latePass, marker 0 of the root row spent at S QL : mm = S QL, front FE, qe = qeLift + up + 3.
   No level, no step bound, not a statement that the machine never halts. *)
From L3 Require lin3e227_upper lin3e257_budget lin3e257_measured lin3e259_index lin3e395_band lin3e573_order lin3e594_prefix lin3e659_bound lin3e664_solid lin3e672_lean lin3e695_base lin3e707_token lin3e714_train lin3e716_iter lin3e716_rear lin3e716_turn lin3e717_paid lin3e725_tag lin3xs6_z_e727_six lin3f27_link lin3h07_young lin3h70_root lin3h92_meter lin3h94_tail lin3h95_scale lin3xs6_z_h97_link lin3i03_meter lin3i38_kept lin3i39_rows lin3i39_tail lin3xs6_z_i39_walk lin3xs6_z_i44_pass lin3xs6_z_i47_metfront lin3v20_room lin3xs6_z_x03_tape lin3x03_tape lin3x03_site lin3x07_fser lin3x07_ftail lin3xs6_z_x07_ffold lin3xs6_z_x07_four lin3xs6_z_x07_site lin3x92_scan lin3xs6_z_x92_scan lin3xb4_cap lin3xs8_lband lin3xs8_ftail lin3ya3_z_xs8_wroute.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h07_all lin3e93_sweep lin3e223_place lin3e227_relay lin3h05_origin lin3e137_cnt lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation passGaps := lin3e594_prefix.passGaps.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation qeLift := lin3xs6_z_x07_four.qeLift.
Local Notation u4 n := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S (lin3h05_origin.pairsO true (lastTurnL (level n)))))))).
(* the root's dates: it is seen from CR on, with first marker h, and can be kept at every later turn *)
Definition readyAt (n CR h:nat) : Prop :=
 lin3h05_origin.first_dateO true (level n)<=CR /\ (forall t,lin3e716_iter.canKeep (d0 n) (r0 n) (CR+t) (savedCount (d0 n) (r0 n) CR h t)) /\ CR<lastTurnL (level n).
Definition refusedAt (n CR h:nat) (B:list run) (FbN:N) (c:Q*tape) : Prop :=
 let QL:=lastTurnL (level n) in exists (T:list run) (post:list lev),
  lin3h07_young.freeAtT n FbN T QL post c /\ lin3e664_solid.intact (d0 n) (r0 n) QL (wideMarker (d0 n) (r0 n) (QL-1)) /\
  runsZ (dP (d0 n)) post T=trailRuns (passGaps (d0 n) (r0 n) QL (wideMarker (d0 n) (r0 n) (QL-1))) (rearAfter (d0 n) (r0 n) CR h (QL-CR) B).
Definition savedAt (n CR h mm:nat) : nat := savedCount (d0 n) (r0 n) CR h (mm-CR).
Definition rearAt (n CR h mm:nat) (B:list run) : list run := rearAfter (d0 n) (r0 n) CR h (mm-CR) B.
Definition lineExit (n mm:nat) (fr:lin3f27_link.front) (qe:nat) : Prop := forall CR h B,readyAt n CR h -> 2*(8*level n+64)<=CR ->
 0<savedAt n CR h mm -> lin3e725_tag.pricesFit (d0 n) (r0 n) mm (savedAt n CR h mm) -> 64<=qe -> qe+1+savedAt n CR h mm<=lin3e714_train.limit (upperP (level n)) ->
 forall FbN c,refusedAt n CR h B FbN c -> exists dst,c -[tm]->+ dst /\
  lin3i03_meter.metAt (wid n FbN) (S n) (lin3xs6_z_h97_link.frontS 9 (upperP (level n)) fr (qe+savedAt n CR h mm)) (den (rearAt n CR h mm B)) dst.
(* the stop's own part of a late ending: the register walks two root visits in one move *)
Definition latePass (n:nat) : Prop := let ka:=level n in let up:=upperP (level n) in let QL:=lastTurnL ka in
 forall (FbN:N) T1 post1 Y pre T2 post2 mid,lin3h05_origin.first_dateO true ka<=QL ->
 lin3i39_tail.beforeShiftO true n FbN QL (denZ up post1 T1) mid -> runsZ up post1 T1=runsZ up pre Y ->
 lin3e672_lean.walks up (lin3h05_origin.atDateO true ka (S QL)) pre Y post2 T2 ->
 exists dst c',mid -[tm]->+ dst /\ 64<=qeLift n /\ lin3xs6_z_i44_pass.enteredM (wid n FbN) (S n) (Nat.even (u4 n)) (qeLift n) c' (runsZ up post2 T2) dst.
Section Stops.
Variable n : nat.
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation QL := (lastTurnL ka).
Hypothesis K : 7<=ka.
Lemma big_up : 128<=up.
Proof. pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as S1. revert S1. unfold upperP,Pnx,PK. generalize (P0K ka). clear. intros. lia. Qed.
Section Root.
Variables (CR h:nat) (B:list run).
Hypothesis RR : readyAt n CR h.
Lemma saved_next i : CR<=i -> savedAt n CR h (S i)=wideMarker (d0 n) (r0 n) i.
Proof. intro L. unfold savedAt. replace (S i-CR) with (S (i-CR)) by (clear - L;lia). cbn [lin3e716_iter.savedCount]. f_equal. clear - L. lia. Qed.
Theorem shift_any (FbN:N) (c:Q*tape) : refusedAt n CR h B FbN c ->
 exists (T1:list run) (post1:list lev) (dst:Q*tape), c -[tm]->+ dst /\
  lin3e664_solid.intact (d0 n) (r0 n) (S QL) (wideMarker (d0 n) (r0 n) QL) /\
  runsZ (dP (d0 n)) post1 T1=trailRuns (passGaps (d0 n) (r0 n) (S QL) (wideMarker (d0 n) (r0 n) QL)) (rearAt n CR h (S QL) B) /\
  lin3i39_tail.beforeShiftO true n FbN QL (denZ up post1 T1) dst.
Proof.
 intros (T & post & Far & I & W). pose proof (proj2 (proj2 RR)) as Late.
 pose proof (conj I W:lin3e716_rear.kept (d0 n) (r0 n) QL (wideMarker (d0 n) (r0 n) (QL-1)) T post _) as Kp.
 destruct (lin3h70_root.bottom_readyL true ka K) as [V Rap].
 pose proof (proj1 (proj2 RR) (QL-CR)) as Ck.
 assert (Lc:savedCount (d0 n) (r0 n) CR h (QL-CR)=wideMarker (d0 n) (r0 n) (QL-1)).
 { remember (QL-CR) as j eqn:E. destruct j as [|j];[exfalso;clear - E Late;lia|]. cbn [lin3e716_iter.savedCount]. f_equal. clear - E. lia. }
 rewrite Lc in Ck. replace (CR+(QL-CR)) with QL in Ck by (clear - Late;lia).
 destruct Ck as (M & J & F & D & P).
 destruct (lin3e716_turn.turn_kept _ _ _ _ _ _ _ V Rap (lin3e695_base.root_lined ka K) P Kp M J F D)
   as (Y & pre & T1 & post1 & Eq & Act & [I1 W1]).
 rewrite (lin3i38_kept.rear_last (d0 n) (r0 n) CR h QL _ Late) in W1.
 pose proof (lin3x03_site.free_split n FbN T QL post c Y pre Far Eq) as Far1.
 rewrite lin3h70_root.bottom_cashL in Act by (clear - K;lia).
 rewrite (@lin3h15_e525_plan.amount_at true) in Act. rewrite <-lin3h07_all.free_true in Far1.
 assert (FD:lin3h05_origin.first_dateO true ka<=QL).
 { exact (Nat.lt_le_incl _ _ (Nat.le_lt_trans _ _ _ (proj1 RR) Late)). }
 destruct (lin3i39_tail.shift_first true n FbN Y QL pre c T1 post1 FD Far1 Act) as (dst & Run & Bs).
 exists T1,post1,dst. split;[exact Run|]. split;[exact I1|]. split;[exact W1|exact Bs].
Qed.
(* the visit after the last turn *)
Theorem walk_any (T1:list run) (post1:list lev) :
 lin3e664_solid.intact (d0 n) (r0 n) (S QL) (wideMarker (d0 n) (r0 n) QL) ->
 runsZ (dP (d0 n)) post1 T1=trailRuns (passGaps (d0 n) (r0 n) (S QL) (wideMarker (d0 n) (r0 n) QL)) (rearAt n CR h (S QL) B) ->
 exists Y pre T2 post2, runsZ up post1 T1=runsZ up pre Y /\
  lin3e672_lean.walks up (lin3h05_origin.atDateO true ka (S QL)) pre Y post2 T2 /\
  runsZ up post2 T2=trailRuns (passGaps (d0 n) (r0 n) (S (S QL)) (savedAt n CR h (S (S QL)))) (rearAt n CR h (S (S QL)) B).
Proof.
 intros I1 W1. pose proof (proj2 (proj2 RR)) as Late.
 pose proof (conj I1 W1:lin3e716_rear.kept (d0 n) (r0 n) (S QL) (wideMarker (d0 n) (r0 n) QL) T1 post1 _) as Kp.
 destruct (lin3h70_root.bottom_readyL true ka K) as [V Rap].
 pose proof (proj1 (proj2 RR) (S QL-CR)) as Ck.
 replace (CR+(S QL-CR)) with (S QL) in Ck by (clear - Late;lia).
 change (savedCount (d0 n) (r0 n) CR h (S QL-CR)) with (savedAt n CR h (S QL)) in Ck.
 rewrite (saved_next QL (Nat.lt_le_incl _ _ Late)) in Ck.
 destruct Ck as (M & J & F & D & P).
 destruct (lin3e716_turn.turn_kept _ _ _ _ _ _ _ V Rap (lin3e695_base.root_lined ka K) P Kp M J F D)
   as (Y & pre & T2 & post2 & Eq & Act & [_ W2]).
 rewrite (saved_next (S QL)) by (clear - Late;lia).
 unfold rearAt in W2.
 pose proof (lin3i38_kept.rear_last (d0 n) (r0 n) CR h (S QL) B ltac:(clear - Late;lia)) as RL.
 replace (S QL-1) with QL in RL by (clear;lia). rewrite RL in W2.
 rewrite lin3h70_root.bottom_cashL in Act by (clear - K;lia).
 rewrite (@lin3h15_e525_plan.amount_at true) in Act.
 exists Y,pre,T2,post2. split;[exact Eq|]. split;[exact Act|exact W2].
Qed.
End Root.
Theorem exit_pass fr0 qe : lin3xs6_z_x07_site.passF n (wid n) fr0 qe -> lineExit n (S QL) (lin3x03_tape.settle fr0) qe.
Proof.
 intros Pa CR h B RR _ Pos Pf Q0 Lm FbN c H.
 destruct (shift_any CR h B RR FbN c H) as (T1 & post1 & mid & Run1 & _ & W1 & Bs).
 unfold lin3e20_zone.denZ in Bs.
 destruct (Pa FbN (runsZ up post1 T1) mid Bs) as (mid2 & c' & Run2 & Cc & En).
 rewrite <-(saved_next CR h QL (Nat.lt_le_incl _ _ (proj2 (proj2 RR)))) in W1.
 destruct (lin3xs6_z_x03_tape.met_entered_frontF (wid n FbN) (S n) fr0 qe c' (d0 n) (r0 n) (S QL) (savedAt n CR h (S QL)) _ T1 post1 mid2
   eq_refl big_up Pf Cc Pos Q0
   ltac:(change (upperP (S (S n)+2)) with up;revert Lm;clear;destruct fr0;cbn [lin3x03_tape.slack];intros;lia) W1 En) as (dst & Run3 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Run2) Run3)|exact At].
Qed.
(* a late ending from the refusal to the second root visit *)
Lemma late_enter CR h B : latePass n -> readyAt n CR h -> forall FbN c,refusedAt n CR h B FbN c ->
 exists dst c',c -[tm]->+ dst /\ 64<=qeLift n /\ lin3xs6_z_i44_pass.enteredM (wid n FbN) (S n) (Nat.even (u4 n)) (qeLift n) c'
  (trailRuns (passGaps (d0 n) (r0 n) (S (S QL)) (savedAt n CR h (S (S QL)))) (rearAt n CR h (S (S QL)) B)) dst.
Proof.
 intros LP RR FbN c H. destruct (shift_any CR h B RR FbN c H) as (T1 & post1 & mid & Run1 & I1 & W1 & Bs).
 destruct (walk_any CR h B RR T1 post1 I1 W1) as (Y & pre & T2 & post2 & Eq & Act & W2).
 destruct (LP FbN T1 post1 Y pre T2 post2 mid (Nat.lt_le_incl _ _ (Nat.le_lt_trans _ _ _ (proj1 RR) (proj2 (proj2 RR)))) Bs Eq Act) as (dst & c' & Run2 & Q64 & En).
 rewrite W2 in En. exists dst,c'. split;[exact (progress_trans _ _ _ _ Run1 Run2)|exact (conj Q64 En)].
Qed.
Theorem exit_late : latePass n -> lineExit n (S (S QL)) (lin3i39_rows.entryFront (Nat.even (u4 n))) (qeLift n).
Proof.
 intros LP CR h B RR _ Pos Pf Q0 Lm FbN c H. destruct (late_enter CR h B LP RR FbN c H) as (mid & c' & Run1 & _ & Et).
 destruct Pf as [Len Tg]. change (dP (d0 n)) with up in Tg.
 destruct (lin3xs6_z_i47_metfront.met_entered_any (wid n FbN) (S n) (Nat.even (u4 n)) (qeLift n) c' _ _ mid big_up Tg Q0
   ltac:(rewrite Len;change (upperP (S (S n)+2)) with up;clear - Lm;lia)
   ltac:(right;intro E0;rewrite E0 in Len;cbn [length] in Len;clear - Len Pos;lia) Et) as (dst & Run4 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run4)|]. rewrite Len in At. exact At.
Qed.
Lemma gaps_none d r u : passGaps d r u 0=nil. Proof. reflexivity. Qed.
Local Notation x0 := (lin3e573_order.valueAt (d0 n) (r0 n) (S QL) 0).
Theorem exit_gone : latePass n -> (lin3e227_upper.tollL up<=x0)%Z -> (x0-lin3e227_upper.tollL up<=64*p4 up)%Z -> lineExit n (S QL) lin3f27_link.FE (qeLift n+up+3).
Proof.
 intros LP Toll FeeC CR h B RR Big Pos Pf Q0 Lm FbN c H. destruct (late_enter CR h B LP RR FbN c H) as (mid & c' & Run1 & Q64 & Et).
 pose proof (proj2 (proj2 RR)) as Late. pose proof (lin3xb4_cap.marker_zeroL ka QL K Toll) as J0. pose proof (lin3xb4_cap.plain_rootL ka K) as Pl.
 set (z:=savedAt n CR h (S QL)) in *.
 destruct (lin3h95_scale.root_lean (d0 n) (r0 n) ka CR K eq_refl eq_refl eq_refl Pl (proj2 (lin3h70_root.bottom_readyL true ka K)) Big) as (Cl & _).
 assert (Fee:lin3e717_paid.endBounds up (qeLift n+up+1) (Z.to_N (x0-lin3e227_upper.tollL up))).
 { refine (lin3x92_scan.zero_fee (d0 n) (r0 n) CR (S QL) _ Pl Cl ltac:(clear - Late;lia) ltac:(clear;lia) _ J0 Toll FeeC). change (dP (d0 n)) with up. clear - Lm. lia. }
 rewrite (saved_next CR h (S QL)),J0,gaps_none in Et by (clear - Late;lia).
 unfold lin3xs6_z_i44_pass.enteredM in Et. cbn [trailRuns] in Et.
 assert (Ez:rearAt n CR h (S (S QL)) B=lin3e716_rear.putRear (d0 n) (r0 n) (S QL) z (rearAt n CR h (S QL) B)).
 { unfold rearAt,z,savedAt. replace (S (S QL)-CR) with (S (S QL-CR)) by (clear - Late;lia).
   cbn [lin3e716_iter.rearAfter]. replace (CR+(S QL-CR)) with (S QL) by (clear - Late;lia). reflexivity. }
 rewrite Ez in Et. set (Rb:=rearAt n CR h (S QL) B) in *.
 assert (St:forall s,lin3xs6_z_i39_walk.entryR 9 (p4 (upperP (S (S n)+2))) (Nat.even (u4 n)) (qeLift n) c' s ->
   exists o len e,lin3i03_meter.StepM s o len e /\ lin3xs6_z_h97_link.frontS 9 up lin3f27_link.FE (qeLift n+up+3+z) e /\
    den (lin3e716_rear.putRear (d0 n) (r0 n) (S QL) z Rb) 0inf=o (den Rb 0inf)).
 { intros s Es.
   assert (F0:lin3xs6_z_e727_six.funding 9 (Nat.even (u4 n)) up (qeLift n) c' s).
   { unfold lin3xs6_z_e727_six.funding. unfold lin3xs6_z_i39_walk.entryR in Es. change (upperP (S (S n)+2)) with up in Es. destruct (Nat.even (u4 n));exact Es. }
   assert (Lz:qeLift n+dP (d0 n)+4+z<=lin3e714_train.limit (dP (d0 n))).
   { change (dP (d0 n)) with up. clear - Lm. lia. }
   destruct (lin3xs6_z_x92_scan.paid_zero (d0 n) (r0 n) 9 (Nat.even (u4 n)) (S QL) z (qeLift n) c' s ltac:(clear;lia) big_up J0 Pos Pf Q64 Lz Toll Fee F0)
     as (o0 & l0 & e0 & Run0 & M0 & D0).
   exists o0,l0,e0. split;[exact Run0|]. split.
   + change (dP (d0 n)) with up in M0. unfold lin3xs6_z_h97_link.frontS. unfold lin3xs6_z_e727_six.funding in M0. exact M0.
   + exact (D0 _). }
 destruct (lin3i03_meter.met_step _ _ _ _ _ _ mid St Et) as (dst & Run4 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run4)|exact At].
Qed.
(* the two bands whose register makes the late move *)
Section Bands.
Hypothesis Irr : ka mod 4=1.
Hypothesis K9 : 9<=ka.
Theorem late_lift : lin3xs6_z_x07_four.fourLift n -> latePass n.
Proof.
 intro Bd. unfold latePass. cbv zeta. intros FbN T1 post1 Y pre T2 post2 mid FD Bs Eq Act.
 pose proof (lin3xs6_z_x07_four.turns_four n Irr K9) as U4. destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & _ & Room2 & Fit & _).
 unfold lin3e20_zone.denZ in Bs.
 destruct (lin3x07_ftail.tail_liftO true n FbN QL (runsZ up post1 T1) Y T2 pre post2 mid FD Room2 Fit Bd Bs
   ltac:(unfold lin3e20_zone.denZ;rewrite Eq;reflexivity) Act) as (g & mid2 & Run2 & Pay & Cap & Tl).
 pose proof Bd as ((_ & _ & _ & En & NoPay) & Va & _).
 destruct (lin3x07_fser.series_liftO true n QL g FD Room2 En NoPay Va Pay) as ((Ser & _ & Sm & _) & (_ & Xa & _ & _)).
 assert (N0:2*S (S (S (S (lin3h05_origin.pairsO true QL))))+4<=cntA (S n) true) by (clear - Room2;lia).
 destruct (lin3xs6_z_x07_ffold.fold_enteredO true n FbN _ _ _ g _ mid2 Ev Lc Ser Sm Xa N0 U4 Pay Cap Tl)
   as (mid3 & qe & c' & Run3 & Sz & (Q64 & _) & _ & _ & Et).
 assert (Eq2:qe=qeLift n) by (unfold lin3xs6_z_x07_four.qeLift;clear - Sz;lia). rewrite Eq2 in Et,Q64.
 exists mid3,c'. split;[exact (progress_trans _ _ _ _ Run2 Run3)|exact (conj Q64 Et)].
Qed.
Theorem late_full : lin3xs8_lband.fullLine n -> latePass n.
Proof.
 intro Bd. unfold latePass. cbv zeta. intros FbN T1 post1 Y pre T2 post2 mid FD Bs Eq Act.
 pose proof (lin3xs6_z_x07_four.turns_four n Irr K9) as U4. destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & _ & Room2 & Fit & _).
 unfold lin3e20_zone.denZ in Bs.
 destruct (lin3xs8_ftail.tail_fullO true n FbN QL (runsZ up post1 T1) Y T2 pre post2 mid FD Room2 Fit Bd Bs
   ltac:(unfold lin3e20_zone.denZ;rewrite Eq;reflexivity) Act) as (g & mid2 & Run2 & Pay & Cap & Tl).
 pose proof Bd as ((_ & _ & _ & En & NoPay) & Va & _).
 destruct (lin3x07_fser.series_liftO true n QL g FD Room2 En NoPay Va Pay) as ((Ser & _ & Sm & _) & (A4 & Xa & _ & _)).
 assert (N0:2*S (S (S (S (lin3h05_origin.pairsO true QL))))+4<=cntA (S n) true) by (clear - Room2;lia).
 destruct (lin3ya3_z_xs8_wroute.even_entered true n FbN _ _ _ g _ mid2 Ev Lc A4 ltac:(apply Nat.lt_0_succ) Ser Sm Xa N0 U4 Pay Cap Tl)
   as (mid3 & qe & c' & Run3 & Sz & Q64 & _ & Et).
 assert (Eq2:qe=qeLift n) by (unfold lin3xs6_z_x07_four.qeLift;clear - Sz;lia). rewrite Eq2 in Et,Q64.
 exists mid3,c'. split;[exact (progress_trans _ _ _ _ Run2 Run3)|exact (conj Q64 Et)].
Qed.
End Bands.
End Stops.

(* lin3xm9_pass: CrossTwo as a stop of the line's last turn for every R up to 60/13: pass_two_lean = lin3x07_cross.pass_twoF without its R <= 15/4 premise, with the room of the lean unit instead.
   Exit front: FV (either parity) when the trail's head is the lean unit, the old frTwo when it is slack or full; the level alone decides which.  Number test twoLeanT.  Level a variable. *)
From L3 Require lin3xm9_room lin3xm9_ser lin3xm9_tail lin3xm9_trail.
From L3 Require lin3xj2_ser lin3v09_head lin3i03_lead lin3i03_walk lin3e223_place lin3e93_sweep lin3e105_skel lin3h96_gap lin3e257_budget lin3e368_origin lin3e395_band lin3f27_link lin3h92_meter lin3h94_tail lin3h94_fold lin3h96_walk lin3i03_fold lin3i03_lead lin3i03_meter lin3i39_tail lin3i42_link lin3v20_cross2 lin3v20_room lin3x03_ltwo lin3x03_tape lin3x07_site lin3x07_cross lin3e221_blocks lin3f12_gap lin3w48_c_y01g_num lin3w48_c_y01g_fast lin3w48_c_w11_tests lin3v20_tail4 lin3e308_factor lin3e137_cnt lin3e36_resK.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e35_kap lin3e20_zone lin3e41_tow lin3e331_unit.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e37_lean lin3e36_res lin3e36_resK lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation slack := lin3x03_tape.slack.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
(* from the shift to the state in front of the rear rows, for either kind of trail (its walk is the hypothesis Tw) *)
Theorem exit_two (o:bool) n Fb Q Rr c (b:bool) :
 let ka:=level n in let m:=S n in let k:=lin3h05_origin.pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=lin3h94_tail.trailIndexO ka o h in let u:=lin3h94_tail.turnsLeftO o m h in
 let fr:=if b then lin3f27_link.FE else lin3f27_link.FV in
 Nat.even m=true -> lin3h94_tail.leftCountO o m=1 ->
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 fitsK ka (lin3e368_origin.pairBase ka o k+10) ->
 lin3e221_blocks.enables ka j d -> ~lin3e221_blocks.enables ka (j+2) (S d) ->
 lin3v09_head.exactRoom ka (i0K ka+(a-2)) (S d) (L6K ka) ->
 (forall w,(2*lin3e93_sweep.p4 (lin3e223_place.upperP ka)<=Z.of_nat w<=64*lin3e93_sweep.p4 (lin3e223_place.upperP ka))%Z -> lin3e105_skel.rN (N.of_nat w)=3 ->
  forall d0,lin3i03_lead.frontP m Fb d0 ->
  exists obj len e q,lin3i03_meter.StepM d0 obj len e /\
   q+(if b then 1 else 0)=2*PK ka+7+u*(PK ka+3)+S d /\
   lin3h96_walk.deadR 9 (lin3e93_sweep.p4 (lin3e223_place.upperP ka)) b q 3 e /\
   den (lin3h94_fold.rearRunsO o n h a (S d) (L6K ka) (lin3f01_enter.trainRuns (PK ka) w Rr)) 0inf=obj (den Rr 0inf)) ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists dst,c -[tm]->+ dst /\
  lin3x03_tape.enteredF (lin3e395_band.initial_width m Fb) m fr (2*PK ka+6+u*(PK ka+3)+S d+slack fr) 3 Rr dst.
Proof.
 intros ka m k j d h a u fr Ev Lc FD Count Fit En Bad Room Tw Bs.
 destruct (lin3v20_cross2.cross_shift o n Fb Q Rr c FD Count Fit En Bs) as (c0 & Run2 & Xc).
 pose proof Xc as (Gt & _).
 destruct Xc as (G & s & x & C & Bound & Sl).
 rewrite <-lin3f12_gap.six_gap in Room.
 destruct (lin3xm9_tail.tail_twoL o n Q _ _ Rr c0 FD Count Fit Bad Room Sl) as (c1 & R1 & Tl).
 pose proof (lin3h94_fold.slot_line o ka Q FD) as I. cbv zeta in I.
 assert (N0:2*S k+4<=cntA (S n) o).
 { clear - Count. unfold k,m,lin3h05_origin.pairsO in *. destruct o;cbn [lin3e368_origin.origin] in *;lia. }
 destruct (lin3i03_fold.met_final_foldO o n Fb (S k) _ _ _ _ c1 Ev Lc I N0 Tl) as (c2 & R2 & F).
 destruct (lin3i03_lead.met_pass_frontO o n Fb (S k) _ _ _ _ c2 Ev Lc F) as (mid & R3 & Fr).
 assert (K3:3<=ka) by (unfold ka,level;clear;lia).
 destruct (lin3h96_gap.crossing_gap ka _ _ s x K3 Gt En C) as (Wb & Rw).
 rewrite lin3f12_gap.six_gap in Fr.
 set (Qe:=fun e:lin3e93_sweep.sst=>lin3i42_link.stateG 9 (lin3e223_place.upperP (S m+2)) (fr,3) (2*PK ka+6+u*(PK ka+3)+S d+slack fr) e).
 match type of Fr with lin3i03_lead.frontM _ _ _ ?R _ =>
  assert (St:forall s0,lin3i03_lead.frontP m Fb s0 -> exists ob len e,lin3i03_meter.StepM s0 ob len e /\ Qe e /\ den R 0inf=ob (den Rr 0inf)) end.
 { intros s0 F0. destruct (Tw _ Wb Rw s0 F0) as (obj & len & e & q & Stp & Sz & De & Dn).
   exists obj,len,e. split;[exact Stp|]. split;[|exact Dn].
   unfold Qe,fr. revert Sz De. unfold lin3h96_walk.deadR. generalize (u*(PK ka+3)). intros v Sz De.
   destruct b;cbn [slack];match goal with |- lin3i42_link.stateG _ _ _ ?y _ => replace y with q by (clear - Sz;lia) end;exact De. }
 destruct (lin3i03_meter.met_step _ m (lin3i03_lead.frontP m Fb) Qe _ (den Rr) mid St Fr) as (dst & R4 & Md).
 exists dst. split;[|exact Md].
 exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run2
     (evstep_progress_trans _ _ _ _ R1 R2)) R3) R4).
Qed.
Section Cross.
Variable n:nat.
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S kk)).
Definition twoGates : Prop := lin3e221_blocks.enables ka jj dd /\ ~lin3e221_blocks.enables ka (jj+2) (S dd).
(* a lean head in the closing gap leaves in FV for either parity of u2, a slack or full head in the old front frTwo u2; which of the two is decided by the level alone *)
Theorem pass_two_lean : ka mod 4=1 -> 9<=ka -> first_dateO true ka<=QL -> twoGates -> lin3xm9_room.twoRoomL n ->
 lin3x07_site.passF n (wid n) lin3f27_link.FV (lin3x03_ltwo.qeTwo n) \/
 lin3x07_site.passF n (wid n) (lin3x03_ltwo.frTwo u2) (lin3x03_ltwo.qeTwo n).
Proof.
 intros Irr K9 FD (En & Bad) Lr. assert (K:7<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & _ & Fit & _ & _ & U4).
 unfold lin3xm9_room.twoRoomL in Lr. change (lin3xm9_room.twoT n) with (S dd) in Lr.
 change (lin3xm9_room.twoI n) with (i0K ka+(lin3h94_tail.trailIndexO ka true (S kk)-2)) in Lr.
 pose proof (lin3xj2_ser.room_exact ka _ _ K Lr) as Ex.
 destruct (lin3xm9_ser.series_twoL true n QL (L6K ka) FD Count En Bad Ex (N.le_refl _)) as (Ser & _ & Sm).
 destruct Ser as [Ser|(Ser & T14)];[right|left].
 - intros FbN Rr c Bs.
   destruct (exit_two true n FbN QL Rr c (Nat.even u2) Ev Lc FD Count Fit En Bad Ex) as (dst & Run & Pd);[|exact Bs|].
   + intros w Wb Rw d0 F0. rewrite <-lin3f12_gap.six_gap in Ser.
     destruct (lin3xm9_trail.trail_twoW true n FbN QL w Rr Ev Lc FD Count Ser Sm U4 Wb d0 F0) as (obj & len & e & q & St & Sz & De & Dn).
     rewrite Rw in De. rewrite lin3f12_gap.six_gap in Dn. exists obj,len,e,q. exact (conj St (conj Sz (conj De Dn))).
   + exists dst. exists 3. split;[exact Run|]. split;[left;reflexivity|exact Pd].
 - intros FbN Rr c Bs.
   destruct (exit_two true n FbN QL Rr c false Ev Lc FD Count Fit En Bad Ex) as (dst & Run & Pd);[|exact Bs|].
   + intros w Wb Rw d0 F0.
     destruct (lin3xm9_trail.trail_twoL true n FbN QL w Rr Ev Lc FD Count Lr T14 Ser Sm U4 Wb Rw d0 F0) as (obj & len & e & q & St & Sz & De & Dn).
     exists obj,len,e,q. split;[exact St|]. split;[rewrite Nat.add_0_r;exact Sz|exact (conj De Dn)].
   + exists dst. exists 3. split;[exact Run|]. split;[left;reflexivity|exact Pd].
Qed.
End Cross.
Local Open Scope Z_scope.
From L3 Require Import lin3e27_geo lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
Local Opaque pK lin3e35_kap.P0K Yq Z.pow lin3h92_meter.lastTurnL.
(* the two gates from the line's measured meter: 5y < 2^pK <= 5*1021*y (lin3x25_turn.line_two_full without its third part) *)
Theorem two_gates n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat ->
 0<y -> 5*y<2^pK k -> 2^pK k<=5*1021*y -> twoGates n.
Proof.
 intros k Q y K FD Y A B. unfold twoGates. fold k. fold Q.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K;lia) Lg) as (B1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 split.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite U. exact A.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite B1,U. clear - Y B. generalize dependent (2^pK k). intros. lia.
Qed.
From L3 Require Import lin3w48_c_w11_tests lin3w48_c_y01g_fast lin3w48_c_y01g_num lin3ex6u_base lin3y01g_cap.
Local Open Scope bool_scope.
(* the stop's number test: LEVEL value, last turn; all of CrossTwo up to R = 60/13 *)
Definition twoLeanT (k:nat) (Q:Z) : bool := firstT k Q &&& underT k Q 1281 256 &&& overT k Q (60*1021) 13.
Section Num.
Variables (n:nat) (Q:Z).
Hypothesis K : (9<=level n)%nat.
Hypothesis T : turnT (level n) Q=true.
Theorem pass_two_num : (level n mod 4=1)%nat -> twoLeanT (level n) Q=true ->
 exists fr,lin3x07_site.passF n (fun FbN=>lin3e395_band.initial_width (S n) FbN) fr (lin3x03_ltwo.qeTwo n).
Proof.
 intros K41 H. assert (K7:(7<=level n)%nat) by (clear - K;lia). unfold twoLeanT in H. repeat rewrite lazy_and in H. destruct H as ((F & A) & B). destruct (band_base n Q T) as (E & Y & P).
 apply (under_ok _ _ Q E Y 1281 256 ltac:(discriminate) ltac:(discriminate)) in A. apply (over_ok _ _ Q E Y (60*1021) 13 ltac:(discriminate) ltac:(discriminate)) in B.
 pose proof (first_ok n Q K7 T F) as Fd.
 assert (A':5*measuredL (level n) (lastTurnL (level n))<2^pK (level n)) by (revert A P;generalize (measuredL (level n) (lastTurnL (level n))) (2^pK (level n));clear;intros;lia).
 assert (B':2^pK (level n)<=5*1021*measuredL (level n) (lastTurnL (level n))) by (revert B P;generalize (measuredL (level n) (lastTurnL (level n))) (2^pK (level n));clear;intros;lia).
 destruct (pass_two_lean n K41 K Fd (two_gates n K7 Fd P A' B') (lin3xm9_room.lean_roomTwo n K7 Fd P A' B)) as [Pa|Pa];eexists;exact Pa.
Qed.
End Num.

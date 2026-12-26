(* lin3ya7_rest, by hand (stage lin3ya7): THE REST AFTER ANY LINE STOP, for any root law and any rows given as links; and the rest tests over the three root kinds of a LineLevel.
   exits    : exit_kind: every LineStopK (pass, lift, full) is a lineExit; the three kinds are one.
   exit_rest: the rest from (mm, fr, qe): root law + rowsGiven + winOK.
   passG, lateG, goneG tab root: rest tests for the three exits, root ordinary, empty or lean, rows from ANY table that gives rowsGiven.
   No checker of its own beyond these conjunctions of stored tests, no level, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require lin3e9_unit lin3e227_upper lin3e257_measured lin3e259_index lin3e573_order lin3e584_row lin3e659_bound lin3e714_train lin3e716_iter lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3h94_tail lin3i22_rear lin3i39_rows lin3i42_link lin3i43_size lin3v05_band lin3v06_coarse lin3i48_shape lin3i49_form lin3ex6_open lin3e93_sweep lin3v05_end lin3v19_floor lin3v20_mid lin3v23_chain lin3v23_low lin3w03_size lin3xs6_z_w03_size lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3x03_mid lin3x03_tape lin3x07_site lin3xs6_z_x07_four lin3xs6_z_x07_short lin3xs6_z_x07_site lin3x10_leanroot lin3x11_line lin3x14_line lin3xs6_z_x14_line lin3x21_open lin3x31_empty lin3xs6_z_x31_line lin3x32_frame lin3x32_line lin3xb7_link lin3xs6_z_xb7_link lin3xg2_call lin3xs6_z_xg2_kind lin3xs8_lband lin3xs6_z_x14_guard lin3xe1_wire lin3ya0_width lin3ya0_z_xg2_level lin3xs6_z_ex6u_base lin3ya3_z_xs4_line lin3ya7_exit lin3ya7_step lin3ya7_roots.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e35_kap lin3e221_loop lin3e223_place lin3y01h_cap lin3ex6u_base lin3xg2_level lin3ya0_free lin3ya3_line lin3ya3_lstop lin3ya7_exit lin3ya7_step lin3ya7_roots.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation FV := lin3f27_link.FV.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation QLn n := (lastTurnL (level n)).
Local Notation qeShort := lin3xs6_z_x07_short.qeShort.
Local Notation qeLift := lin3xs6_z_x07_four.qeLift.
Local Notation u4 n := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S (lin3h05_origin.pairsO true (lastTurnL (level n)))))))).
(* THE STOP KINDS ARE ONE: each is an exit (mm, fr, qe), with its size *)
Definition goneStop (N:nat) : Prop := latePass N /\ (lin3e227_upper.tollL (upn N)<=lastValue N)%Z /\ (lastValue N-lin3e227_upper.tollL (upn N)<=64*lin3e93_sweep.p4 (upn N))%Z.
Theorem late_kinds N : 9<=level N -> level N mod 4=1 -> (lin3xs6_z_x07_four.fourLift N \/ lin3xs8_lband.fullLine N) -> latePass N.
Proof. intros K9 K41 [H|H];[exact (late_lift N K41 K9 H)|exact (late_full N K41 K9 H)]. Qed.
Theorem exit_kind N kd : 9<=level N -> level N mod 4=1 -> LineStopK N kd -> exists mm fr qe,lineExit N mm fr qe /\ fr<>FV /\ (mm=S (QLn N) \/ mm=S (S (QLn N))).
Proof.
 intros K9 K41 H. assert (K7:7<=level N) by (clear - K9;lia). destruct kd.
 - destruct H as (fr & qe & Pa & _). exists (S (QLn N)),(lin3x03_tape.settle fr),qe. split;[exact (exit_pass N K7 fr qe Pa)|]. split;[destruct fr;discriminate|left;reflexivity].
 - do 3 eexists. split;[exact (exit_late N K7 (late_lift N K41 K9 H))|]. split;[destruct (Nat.even (u4 N));discriminate|right;reflexivity].
 - destruct H as (B & To & Fe). do 3 eexists. split;[exact (exit_gone N K7 (late_full N K41 K9 B) To Fe)|]. split;[discriminate|left;reflexivity].
Qed.
(* INTERFACE, row side: what line_step reads of the rows *)
Definition rowsGiven (N m CR QE:nat) : Prop := exists lc lt qs hc P g ws all,
 lin3xg2_call.midOrbitG N m 80 lc lt qs hc P g ws /\ (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) /\ length all=N /\
 rowsGrow all+rowGrow (d0 N) (r0 N) CR (S QE)<=8*dP (lin3e584_row.profile (level N) (N-2)) /\
 (forall f0 lo hi,Z.to_nat (10+Z.of_nat (length all)-536870912)+(lin3f27_fold.liftP (length all) (Pnx (upn N))+39)<=lo -> hi+rowsGrow all+4<=limit (Pnx (upn N)) ->
  lin3xs6_z_xb7_link.linkOK 10 (Pnx (upn N)) (f0,3) (F1,3) lo hi all).
Theorem given_fact N m CR QE : lin3xs6_z_xg2_kind.rowsFact N m CR QE -> rowsGiven N m CR QE.
Proof.
 intros (lc & lt & qs & hc & P & g & ws & all & fs & Orb & Sh & Len & Gr & Fr & La). do 8 eexists. split;[exact Orb|]. split;[exact Sh|]. split;[exact Len|]. split;[exact Gr|].
 intros f0 lo hi Lo Hi. destruct (lin3xs6_z_x14_guard.rows_all_two all fs 10 (Pnx (upn N)) (f0,3) lo hi (Fr f0) Lo Hi) as (Ro & Rf).
 pose proof (lin3xs6_z_xb7_link.link_rows _ _ _ _ _ _ Ro) as H. rewrite Rf,La in H. exact H.
Qed.
(* the gone exit needs no growth test of its own: rows measured to either end will do *)
Lemma saved_le n CR h t : readyAt n CR h -> lin3e716_iter.savedCount (d0 n) (r0 n) CR h t<=CR+t.
Proof. intros (_ & Keep & _). exact (proj1 (Keep t)). Qed.
Lemma grow_back n CR h : readyAt n CR h -> rowGrow (d0 n) (r0 n) CR (S (QLn n))<=rowGrow (d0 n) (r0 n) CR (S (S (QLn n)))+S (QLn n).
Proof.
 intro RR. pose proof (saved_le n CR h (S (QLn n)-CR) RR) as A. pose proof (proj2 (proj2 RR)) as Late. unfold lin3f27_link.rowGrow.
 replace (S (S (QLn n))-CR) with (S (S (QLn n)-CR)) by (clear - Late;lia). replace (S (QLn n)-CR) with (S (QLn n-CR)) in * by (clear - Late;lia).
 cbn [lin3e716_iter.savedCount] in *. rewrite (Nat.mul_succ_l (S (QLn n-CR))). revert A. replace (CR+S (QLn n-CR)) with (S (QLn n)) by (clear - Late;lia).
 generalize (S (QLn n-CR)*(dP (d0 n)+3)). intros. lia.
Qed.
Theorem win_gone n z CR g : level n=z+7 -> CR<QLn n -> lin3xs6_z_x14_line.sizesLift n z CR -> g<=8*topT n z+S (QLn n) -> winOK n z CR (S (QLn n)) (qeLift n+upn n+3) g.
Proof.
 intros K Lt N G. unfold winOK. cbv zeta. destruct N as (H1 & H & Q & H4 & D & _ & Q10). destruct (lin3v05_band.top_facts (level n) z K) as (Fp & Hx & L1 & L2 & Hz & F2 & _). cbv zeta in Fp,Hx,L1,L2,Hz,F2.
 pose proof (lin3w03_size.limit_up (level n) z K) as Lu. pose proof (lin3x11_line.high_arith _ _ _ _ L1 H) as A. pose proof (lin3x11_line.small_arith _ _ _ L1 ltac:(clear - Hz Fp F2;lia)) as B.
 pose proof (lin3x11_line.low_arith _ _ _ _ _ L2 H4 D) as A2.
 assert (E:(S (S (QLn n))-CR)*(upn n+3)+(S (S (QLn n))-CR)=4*(S (S (QLn n))-CR)*(2*P0K (level n)+5)).
 { replace (upn n) with (4*(2*P0K (level n)+2)+8) by reflexivity. ring. }
 replace (S (S (QLn n))-CR) with (S (S (QLn n)-CR)) in * by (clear - Lt;lia). rewrite Nat.mul_succ_l in E.
 assert (H5:4*z<=P0K (level n)) by (pose proof (lin3v06_coarse.level_system n z K) as (_ & FZ & _);cbv zeta in FZ;clear - FZ Fp;lia).
 pose proof (lin3xs6_z_x14_line.floor_arith _ _ _ _ _ _ L2 H1 Hz H5) as Fl.
 rewrite (lin3x14_line.qe_lift n:qeLift n=_). assert (Up:upn n=8*P0K (level n)+16) by (unfold upperP,Pnx,PK;clear;lia).
 revert Hx F2 Lu A A2 B D Hz Q Q10 G Fp E Fl Up. generalize ((S (QLn n)-CR)*(upn n+3)) (4*S (S (QLn n)-CR)*(2*P0K (level n)+5)) (u4 n*(2*P0K (level n)+5)) (QLn n) (limit (upn n)) (topT n z) (4^(5+z)) (P0K (level n)) (upn n).
 generalize (S (QLn n)-CR). clear. intros. repeat split;[lia|lia|lia|lia].
Qed.
(* THE REST: any exit, any root law, any rows *)
Theorem exit_rest z m CR h Br f QE fr qe (src dst0:Q*tape) : let N:=S (S (S (S z))) in
 1<=z -> 9<=level N -> level N mod 4=1 -> lin3ex6_open.openReady (level N) -> 2*(8*level N+64)<=CR -> CR<=QE -> (valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upn N))%Z ->
 rootLaw N m CR h Br (f,3) -> lineExit N (S QE) fr qe -> fr<>FV ->
 (exists lc lt qs hc P g ws all,lin3xg2_call.midOrbitG N m 80 lc lt qs hc P g ws /\ (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) /\ length all=N /\ winOK N (S z) CR (S QE) qe (rowsGrow all+rowGrow (d0 N) (r0 N) CR (S QE)) /\
  (forall lo hi,Z.to_nat (10+Z.of_nat (length all)-536870912)+(lin3f27_fold.liftP (length all) (Pnx (upn N))+39)<=lo -> hi+rowsGrow all+4<=limit (Pnx (upn N)) -> lin3xs6_z_xb7_link.linkOK 10 (Pnx (upn N)) (f,3) (F1,3) lo hi all)) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (S (S (S z))) z dst0 -> exists dst,src -[tm]->+ dst /\ entryF N (S (S z)) dst.
Proof.
 intros N Z1 K9 K41 Lf Big Late Zero RL Ex Nf (lc & lt & qs & hc & P & g & ws & all & Orb & Sh & Len & Win & Lk) Start Run En. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand).
 assert (Ek:level (S (S (S z)))=z+7) by (unfold level;clear;lia). assert (EN:level N=S z+7) by (unfold N,level;clear;lia).
 assert (K4:level (S (S (S z))) mod 4=0).
 { change (level N) with (S (level (S (S (S z))))) in K41. revert K41. generalize (level (S (S (S z)))). clear. intros k H. pose proof (Nat.div_mod k 4 ltac:(discriminate)). pose proof (Nat.div_mod (S k) 4 ltac:(discriminate)). pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)). lia. }
 refine (line_step lowa lowb (S (S z)) z hh rc cb m 80 lc lt qs hc P g ws CR h Br (f,3) QE fr qe src dst0 Ek K4 Z1 (Z.le_refl _) Hand (conj K9 (le_n _)) I I Lf Orb Big Late Zero RL Ex Nf _ Start Run Out).
 intros wz M. rewrite (Sh wz M). split;[exact Len|]. split;[exact Win|]. exists 3. destruct Win as (Fl & _ & _ & Hc). cbv zeta in Fl. apply Lk.
 - rewrite Len. pose proof (lin3i48_shape.scale_top (level N) (S z)) as St. change (3+S z) with N in St. rewrite St.
   assert (EZ:Z.of_nat N=(4+Z.of_nat z)%Z) by (unfold N;clear;lia). assert (EZ2:Z.of_nat (S z)=(1+Z.of_nat z)%Z) by (clear;lia). rewrite EZ. rewrite EZ2 in Fl.
   revert Fl. change (dP (lin3e584_row.profile (level N) (S (S z)))) with (topT N (S z)). generalize (topT N (S z)) qe. clear. intros. lia.
 - pose proof (lin3i49_form.limit_mono (upn N) (Pnx (upn N)) ltac:(clear;unfold Pnx;generalize (upn N);intro;lia)) as Lm. revert Hc Lm. change (S (S (S (S z)))) with N.
   generalize qe (limit (upn N)) (limit (Pnx (upn N))) (rowsGrow all) (rowGrow (d0 N) (r0 N) CR (S QE)). clear. intros. lia.
Qed.
(* the root kinds of a LineLevel give root laws *)
Lemma law_fact N r m L : 7<=level N -> level N<=16*m+43 -> rootFact N r m -> (forall Q,Q<startAt r m -> lin3h05_origin.roomAtO true N Q) -> startAt r m<=L -> (valueAt (d0 N) (r0 N) L 0<=lin3e9_unit.AP (upn N))%Z ->
 exists h Br f,rootLaw N m (startAt r m) h Br (f,3).
Proof.
 intros K HD RF Room Late Zero. unfold rootFact in RF. unfold startAt in *. destruct (lR r).
 - destruct RF as (T0 & RD). do 3 eexists. exact (law_ordinary N m (lT r) L T0 K HD RD Room Late Zero).
 - destruct RF as (T0 & LR & Band). rewrite T0 in *. assert (E:lin3x03_mid.cutDate m 0=4*m+12) by (unfold lin3x03_mid.cutDate;clear;lia). rewrite E in *.
   destruct (law_lean N m K HD LR Band (fun Q H=>Room Q (le_S _ _ H))) as (Br & RL). do 3 eexists. exact RL.
 - destruct RF as (T0 & Em). do 3 eexists. exact (law_empty N m (lT r) K HD T0 Em (fun Q H=>Room Q (le_S _ _ H))).
Qed.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
(* INTERFACE, root side: a root test has to give a root law at the date startAt, for any last visit L whose marker 0 is not spent *)
Definition rootGives (root:nat->LineLevel->bool) : Prop := forall N r m L,7<=level N -> level N<=16*m+43 -> Z.of_nat m=lM r -> root N r=true -> startAt r m<lastTurnL (level N) -> (forall Q,Q<startAt r m -> lin3h05_origin.roomAtO true N Q) ->
 startAt r m<=L -> (valueAt (d0 N) (r0 N) L 0<=lin3e9_unit.AP (upn N))%Z ->
 (exists h Br f,rootLaw N m (startAt r m) h Br (f,3)) /\ (forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true (level N) Q).
Theorem root_three root : rootSound root -> rootGives root.
Proof.
 intros Root N r m L K HD V H Lt Room Late Zero. pose proof (Root N r m K V Lt H) as RF. split;[exact (law_fact N r m L K HD RF Room Late Zero)|].
 intros Q HQ. unfold rootFact in RF. destruct (lR r).
 - apply (proj1 (proj2 RF)). unfold lin3x03_mid.cutDate. clear - HQ. lia.
 - apply (proj1 (proj1 (proj2 RF))). clear - HQ. lia.
 - apply (proj1 (proj2 RF)). unfold lin3x03_mid.cutDate. clear - HQ. lia.
Qed.
Definition rootOr (a b:nat->LineLevel->bool) (N:nat) (r:LineLevel) : bool := if a N r then true else b N r.
Theorem root_or a b : rootGives a -> rootGives b -> rootGives (rootOr a b).
Proof. intros A B N r m L K HD V H. unfold rootOr in H. destruct (a N r) eqn:E;[exact (A N r m L K HD V E)|exact (B N r m L K HD V H)]. Qed.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
(* INTERFACE, table side: tableSound with rowsGiven, for a table asked to its own end *)
Definition tableGiven (tab:nat->LineLevel->bool) : Prop := forall N r m CR QE,
 9<=level N<=level N -> Z.of_nat m=lM r -> lin3ex6_open.openReady (level N) -> (forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true (level N) Q) ->
 (forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true N Q) ->
 CR<S QE -> Z.of_nat CR=startZ r -> Z.of_nat QE=endZ r -> tab N r=true -> rowsGiven N m CR QE.
Theorem given_table tab : lin3ya0_z_xg2_level.tableSound tab -> tableGiven tab.
Proof. intros T N r m CR QE K V Lf Li Ro Lt Es Ee H. exact (given_fact N m CR QE (T N r m CR QE K V Lf Li Ro (Z.le_refl _) Lt Es Ee H)). Qed.
Section Checker.
Variables tab root : nat -> LineLevel -> bool.
Definition headG (N:nat) (r:LineLevel) : bool := lin3xs6_z_ex6u_base.classT N r &&& (lin3ya0_z_w48_c_y01g_num.turnT (level N) (lQ r) &&& lin3w48_c_y01g_num.roomT (level N) (startZ r) (lQ r) &&& root N r).
Definition liftSizeT (N:nat) (r:LineLevel) : bool := lin3w48_c_y01g_num.sizeT 2 N (N-3) (lQ r) (lQ r+1) (startZ r).
Definition isLift (r:LineLevel) : bool := match lS r with MergeLift => true | _ => false end.
Definition passG (N:nat) (r:LineLevel) : bool := headG N (lin3xe1_wire.asPass r) &&& (lin3w48_c_y01g_num.sizeT 0 N (N-3) (lQ r) (lQ r) (startZ r) &&& lin3ya0_z_w48_c_y01g_num.zeroT0 (level N) (lQ r)) &&& tab N (lin3xe1_wire.asPass r).
Definition lateG (N:nat) (r:LineLevel) : bool := headG N r &&& (isLift r &&& liftSizeT N r &&& lin3ya0_z_w48_c_y01g_num.zeroT0 (level N) (lQ r+1)) &&& tab N r.
(* rows measured to either end: lS r = MergeLift asks them to the visit after the last turn, any other lS to the last turn *)
Definition goneG (N:nat) (r:LineLevel) : bool := headG N r &&& (liftSizeT N r &&& lin3ya0_z_w48_c_y01g_num.zeroT0 (level N) (lQ r)) &&& tab N r.
Definition headFacts (z:nat) (r:LineLevel) : Prop := let N:=S (S (S (S z))) in let m:=Z.to_nat (lM r) in let CR:=startAt r m in
 1<=z /\ 9<=level N /\ level N mod 4=1 /\ lin3ex6_open.openReady (level N) /\ Z.of_nat m=lM r /\ level N<=16*m+43 /\ 2*(8*level N+64)<CR /\
 Z.of_nat CR=startZ r /\ Z.of_nat (QLn N)=lQ r /\ CR<QLn N /\ (forall Q,Q<CR -> lin3h05_origin.roomAtO true N Q) /\ root N r=true /\
 (forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true N Q).
Lemma head_five N r : headG N r=true -> 5<=N.
Proof. intro T. unfold headG,lin3xs6_z_ex6u_base.classT in T. repeat rewrite lazy_and in T. apply Nat.leb_le. tauto. Qed.
Lemma head_turn N r : headG N r=true -> lin3ya0_z_w48_c_y01g_num.turnT (level N) (lQ r)=true.
Proof. intro T. unfold headG in T. repeat rewrite lazy_and in T. tauto. Qed.
Theorem head_facts z r : headG (S (S (S (S z)))) r=true -> headFacts z r.
Proof.
 intro H. pose proof (head_turn _ _ H) as Tu. unfold headG,lin3xs6_z_ex6u_base.classT in H. repeat rewrite lazy_and in H. destruct H as (((((A & O) & B) & E) & F) & ((_ & Rm) & Rt)).
 apply Nat.leb_le in A. apply Nat.eqb_eq in E. apply Z.leb_le in F. unfold headFacts. cbv zeta. set (N:=S (S (S (S z)))) in *. set (m:=Z.to_nat (lM r)) in *.
 assert (V:Z.of_nat m=lM r) by (unfold m;apply Z2Nat.id;clear - F;lia). assert (K:9<=level N) by (unfold N,level;clear - A;lia).
 assert (M1:1000+4*level N<=m) by (clear - V F;lia).
 assert (Es:Z.of_nat (startAt r m)=startZ r) by (unfold startAt,startZ,cutZ,lin3x03_mid.cutDate;destruct (lR r);clear - V;lia).
 pose proof (proj2 (lin3ya0_z_w48_c_y01g_num.turn_ok _ _ Tu)) as Lq.
 pose proof (lin3w48_c_y01g_num.room_ok N (startAt r m) (startZ r) (lQ r) K E Es Lq Rm) as (Lt & Ro).
 assert (S1:4*m+12<=startAt r m) by (unfold startAt,lin3x03_mid.cutDate;destruct (lR r);clear;lia).
 split;[clear - A;lia|]. split;[exact K|]. split;[exact E|]. split;[exact (lin3ex6_open.ready_of _ O)|]. split;[exact V|]. split;[clear - M1;lia|]. split;[clear - M1 S1;lia|].
 split;[exact Es|]. split;[exact Lq|]. split;[exact Lt|]. split;[exact Ro|]. split;[exact Rt|]. intros Q HQ. apply Ro. clear - HQ S1. lia.
Qed.
Definition stepFrom (N:nat) : Prop := forall src dst0:Q*tape,c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> exists dst,src -[tm]->+ dst /\ entryF N (N-2) dst.
(* INTERFACE, root and rows together: from the head and the table to the step after ANY exit whose last visit is QE, rows measured to QE'.  core_plain gives it from a root law and rows as links; the low root of cut remainder 3, whose rows are bumped, gives it in its own way (lin3ya7_third). *)
Definition coreGives : Prop := forall z r QE QE' fr qe,headFacts z r -> let N:=S (S (S (S z))) in let m:=Z.to_nat (lM r) in let CR:=startAt r m in
 tab N r=true -> CR<S QE' -> Z.of_nat QE'=endZ r -> CR<=QE -> (valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upn N))%Z -> lineExit N (S QE) fr qe -> fr<>FV ->
 (forall ws h,readyAt N CR h -> rowsGrow ws+rowGrow (d0 N) (r0 N) CR (S QE')<=8*topT N (S z) -> winOK N (S z) CR (S QE) qe (rowsGrow ws+rowGrow (d0 N) (r0 N) CR (S QE))) -> stepFrom N.
Theorem core_plain : tableGiven tab -> rootGives root -> coreGives.
Proof.
 intros Tab Root z r QE QE' fr qe (Z1 & K9 & K41 & Lf & V & HD & Big & Es & Lq & Lt & Ro & RT & Rm) N m CR Tb Lq' Ee Late Zero Ex Nf Win src dst0 Start Run En.
 assert (K7:7<=level N) by (clear - K9;unfold N;lia).
 destruct (Root N r m QE K7 HD V RT Lt Ro Late Zero) as ((h & Br & f & RL) & Li).
 destruct (Tab N r m CR QE' (conj K9 (le_n _)) V Lf Li Rm Lq' Es Ee Tb) as (lc & lt & qs & hc & P & g & ws & all & Orb & Sh & Len & Gr & Lk).
 change (lin3x32_frame.lineEntry (S (S (S z))) (z-0) dst0) in En. rewrite Nat.sub_0_r in En.
 refine (exit_rest z m CR h Br f QE fr qe src dst0 Z1 K9 K41 Lf (Nat.lt_le_incl _ _ Big) Late Zero RL Ex Nf _ Start Run En).
 do 8 eexists. split;[exact Orb|]. split;[exact Sh|]. split;[exact Len|]. split;[exact (Win _ h (proj1 RL) Gr)|]. intros lo hi. exact (Lk f lo hi).
Qed.
Hypothesis Core : coreGives.
Theorem pass_rest N r : passG N r=true -> LineStopK N KPass -> stepFrom N.
Proof.
 intros T (fr0 & qe & Pa & Near). unfold passG in T. repeat rewrite lazy_and in T. destruct T as ((H & (Si & Zt)) & Tb).
 destruct (big N (head_five _ _ H)) as (z & E). subst N. pose proof (head_facts z _ H) as HF. pose proof HF as (Z1 & K9 & K41 & Lf & V & HD & Big & Es & Lq & Lt & Ro & RT & Rm).
 set (N:=S (S (S (S z)))) in *. assert (K7:7<=level N) by (clear - K9;lia). assert (EN:level N=S z+7) by (unfold N,level;clear;lia).
 refine (Core z (lin3xe1_wire.asPass r) (QLn N) (QLn N) (lin3x03_tape.settle fr0) qe HF Tb (le_S _ _ Lt) _ (Nat.lt_le_incl _ _ Lt) (lin3ya0_z_w48_c_y01g_num.zero_ok (level N) (QLn N) (lQ r) K7 Lq Zt) (exit_pass N K7 fr0 qe Pa) ltac:(destruct fr0;discriminate) _).
 - rewrite Lq. unfold endZ. cbn [lin3xe1_wire.asPass lS lQ]. clear. lia.
 - intros ws h _ G. exact (win_pass N (S z) _ qe ws EN (lin3w48_c_y01g_num.full_ok N (S z) _ (lQ r) (startZ r) Lq Es Si) Near G).
Qed.
Theorem late_rest N r : lateG N r=true -> latePass N -> stepFrom N.
Proof.
 intros T LP. unfold lateG,liftSizeT in T. repeat rewrite lazy_and in T. destruct T as ((H & ((Is & Si) & Zt)) & Tb).
 destruct (big N (head_five _ _ H)) as (z & E). subst N. pose proof (head_facts z _ H) as HF. pose proof HF as (Z1 & K9 & K41 & Lf & V & HD & Big & Es & Lq & Lt & Ro & RT & Rm).
 set (N:=S (S (S (S z)))) in *. assert (K7:7<=level N) by (clear - K9;lia). assert (EN:level N=S z+7) by (unfold N,level;clear;lia).
 assert (Eq:Z.of_nat (S (QLn N))=(lQ r+1)%Z) by (clear - Lq;lia).
 refine (Core z r (S (QLn N)) (S (QLn N)) _ _ HF Tb (le_S _ _ (le_S _ _ Lt)) _ (le_S _ _ (Nat.lt_le_incl _ _ Lt)) (lin3ya0_z_w48_c_y01g_num.zero_ok (level N) _ (lQ r+1) K7 Eq Zt) (exit_late N K7 LP) ltac:(destruct (Nat.even (u4 N));discriminate) _).
 - rewrite Eq. unfold endZ. unfold isLift in Is. destruct (lS r);try discriminate Is. reflexivity.
 - intros ws h _ G. exact (win_late N (S z) _ ws EN (lin3w48_c_y01g_num.lifts_size_ok N (S z) _ (lQ r) (startZ r) Lq Es Si) G).
Qed.
Theorem gone_rest N r : goneG N r=true -> goneStop N -> stepFrom N.
Proof.
 intros T (LP & Toll & FeeC). unfold goneG,liftSizeT in T. repeat rewrite lazy_and in T. destruct T as ((H & (Si & Zt)) & Tb).
 destruct (big N (head_five _ _ H)) as (z & E). subst N. pose proof (head_facts z _ H) as HF. pose proof HF as (Z1 & K9 & K41 & Lf & V & HD & Big & Es & Lq & Lt & Ro & RT & Rm).
 set (N:=S (S (S (S z)))) in *. assert (K7:7<=level N) by (clear - K9;lia). assert (EN:level N=S z+7) by (unfold N,level;clear;lia).
 pose proof (lin3w48_c_y01g_num.lifts_size_ok N (S z) _ (lQ r) (startZ r) Lq Es Si) as Sf.
 refine (Core z r (QLn N) (match lS r with MergeLift => S (QLn N) | _ => QLn N end) _ _ HF Tb _ _ (Nat.lt_le_incl _ _ Lt) (lin3ya0_z_w48_c_y01g_num.zero_ok (level N) (QLn N) (lQ r) K7 Lq Zt) (exit_gone N K7 LP Toll FeeC) ltac:(discriminate) _).
 - destruct (lS r);first [exact (le_S _ _ Lt)|exact (le_S _ _ (le_S _ _ Lt))].
 - unfold endZ. destruct (lS r);first [exact (eq_trans Lq (eq_sym (Z.add_0_r _)))|exact (eq_trans (Nat2Z.inj_succ _) (f_equal Z.succ Lq))].
 - intros ws h RR G. refine (win_gone N (S z) _ _ EN Lt Sf _). pose proof (grow_back N _ h RR) as Gb. fold N in G,Gb |- *. revert G Gb. destruct (lS r);clear;intros;lia.
Qed.
Theorem gone_kinds N : 9<=level N -> level N mod 4=1 -> LineStopK N KFull -> goneStop N.
Proof. intros K9 K41 (B & To & Fe). exact (conj (late_full N K41 K9 B) (conj To Fe)). Qed.
Lemma head_ends N r : headG N r=true -> lin3ya0_z_w48_c_y01g_num.turnT (level N) (lQ r)=true /\ 9<=level N /\ level N mod 4=1.
Proof. intro H. destruct (big N (head_five _ _ H)) as (z & E). subst N. destruct (head_facts z r H) as (_ & K9 & K41 & _). exact (conj (head_turn _ _ H) (conj K9 K41)). Qed.
(* THE THREE KINDS OF lin3ya3_lstop, over the three roots *)
Theorem rests_pass : restsK KPass passG.
Proof. intros N r T. split;[exact (fun a b c d e f=>pass_rest N r T f a b c d e)|]. unfold passG in T. repeat rewrite lazy_and in T. exact (head_ends N _ (proj1 (proj1 T))). Qed.
Theorem rests_lift : restsK KLift lateG.
Proof.
 intros N r T. assert (E:headG N r=true) by (unfold lateG in T;repeat rewrite lazy_and in T;tauto). pose proof (head_ends N r E) as (Tu & K9 & K41). split;[|exact (conj Tu (conj K9 K41))].
 intros a b c d e f. exact (late_rest N r T (late_lift N K41 K9 f) a b c d e).
Qed.
Theorem rests_full : restsK KFull goneG.
Proof.
 intros N r T. assert (E:headG N r=true) by (unfold goneG in T;repeat rewrite lazy_and in T;tauto). pose proof (head_ends N r E) as (Tu & K9 & K41). split;[|exact (conj Tu (conj K9 K41))].
 intros a b c d e f. exact (gone_rest N r T (gone_kinds N K9 K41 f) a b c d e).
Qed.
End Checker.
End WidthS.

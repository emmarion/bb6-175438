(* lin3ya3_lstop, by hand (stage lin3ya3): THE LINE STOP IN ONE FORM, every kind with its exit as a value, over the base lin3ya0.
   LineStopK N kd is a statement about the level alone: KPass = LinePass, KLift = fourLift (last visit S (S QL)), KFull = FullStop: the whole merge 75/11 < R <= 160, whose last visit S QL pays the toll at marker 0 (law lin3xs8_lstop.line_full_zero).
   exit_lift, exit_full : after a root with its dates, the stop is lin3x07_site.lineStopV with the exit of its kind.  A KPass stop is a passF: its exit is made by lin3x07_site.stop_passV.
   restK N kd: root and rows walk after ANY stop of kind kd; lineK_sound: a pass test and a rest test of the same kind make a line branch lineG.  LineStop N 0, 1 of lin3ya3_line are KPass, KLift.
   No level, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3r_rules lin3w48_fast lin3e221_loop lin3xh0_line lin3ya0_free lin3ya3_line.
From L3 Require lin3x32_frame lin3xs6_z_x07_four lin3xs6_z_x07_site lin3x07_site lin3x07_four lin3xg2_level lin3y01h_cap lin3y03_num lin3ex6u_base lin3xs6_z_ex6u_base lin3ya3_z_xs4_line lin3ya0_z_exe_zero lin3exeb_level lin3exe_level lin3ya0_z_w48_c_y01g_num lin3w48_c_y01g_num lin3ya0_z_y03_num.
From L3 Require lin3xs8_lband lin3ya3_z_xs8_lband lin3ya3_z_xs8_lline lin3ya3_z_xs8_lstop lin3xb4_cap lin3e573_order lin3e257_measured lin3h15_e504_hist lin3h92_meter lin3e227_upper lin3e223_place lin3e395_band lin3e659_bound lin3e717_paid lin3f27_link lin3i39_rows lin3h94_tail lin3h05_origin lin3e41_tow lin3e83_law lin3e707_token lin3x32_line lin3e9_unit lin3xs6_z_x07_cross lin3h95_scale lin3h70_root lin3x92_scan lin3v20_room lin3x07_fser lin3h96_series lin3i43_size lin3e714_train lin3e227_relay lin3e368_origin lin3e93_sweep lin3e37_lean lin3e35_kap lin3exe_zero.
Local Open Scope nat_scope.
Local Notation lQ := lin3ex6u_base.lQ.
Local Notation P0K := lin3e35_kap.P0K.
Local Notation PK := lin3e35_kap.PK.
(* the value of the root date's row at the visit after the last turn, marker 0 *)
Definition lastValue (N:nat) : Z := lin3e573_order.valueAt (lin3e257_measured.lowD (level N) 3) (@lin3h15_e504_hist.due true (level N) 0) (S (lin3h92_meter.lastTurnL (level N))) 0.
Definition FullStop (N:nat) : Prop := lin3xs8_lband.fullLine N /\
 (lin3e227_upper.tollL (lin3e223_place.upperP (level N))<=lastValue N)%Z /\
 (lastValue N-lin3e227_upper.tollL (lin3e223_place.upperP (level N))<=64*lin3e93_sweep.p4 (lin3e223_place.upperP (level N)))%Z.
Inductive lineKind := KPass | KLift | KFull.
Definition LineStopK (N:nat) (kd:lineKind) : Prop := match kd with KPass => lin3ya3_z_xs4_line.LinePass N | KLift => lin3xs6_z_x07_four.fourLift N | KFull => FullStop N end.
(* what a line stop cover has to give: a stop of some kind *)
Definition LineStopAt (N:nat) : Prop := exists kd,LineStopK N kd.
Theorem kind0 N : LineStopK N KPass=LineStop N 0. Proof. reflexivity. Qed.
Theorem kind1 N : LineStopK N KLift=LineStop N 1. Proof. reflexivity. Qed.
(* the exits as values *)
Local Notation wid N := (fun FbN=>lin3e395_band.initial_width (S N) FbN).
Local Notation u4 N := (lin3h94_tail.turnsLeftO true (S N) (S (S (S (S (lin3h05_origin.pairsO true (lin3h92_meter.lastTurnL (level N)))))))).
Theorem exit_lift N CR v : 9<=level N -> level N mod 4=1 -> lin3x07_site.rootDatesV N CR -> LineStopK N KLift ->
 lin3xs6_z_x07_site.lineStopV N CR v (wid N) (S (S (lin3h92_meter.lastTurnL (level N)))) (lin3i39_rows.entryFront (Nat.even (u4 N))) (lin3xs6_z_x07_four.qeLift N).
Proof. intros K9 K41 RD H. exact (lin3xs6_z_x07_four.line_stop_liftV N CR v ltac:(lia) RD K41 K9 H). Qed.
Lemma full_size N : 9<=level N -> level N mod 4=1 -> lin3h05_origin.first_dateO true (level N)<=lin3h92_meter.lastTurnL (level N) -> lin3xs8_lband.fullLine N ->
 lin3xs6_z_x07_four.qeLift N+lin3e223_place.upperP (level N)+1<=lin3e714_train.limit (lin3e223_place.upperP (level N)).
Proof.
 intros K9 K41 FD B. destruct (lin3v20_room.stop_room N K41 K9) as (_ & _ & _ & Room2 & _). pose proof B as ((_ & _ & _ & En & NoPay) & Va & _).
 destruct (lin3x07_fser.series_liftO true N _ (lin3e37_lean.L6K (level N)) FD Room2 En NoPay Va (N.le_refl _)) as ((_ & _ & Sm & _) & _).
 pose proof (lin3h96_series.count_smallO true N) as Cs. unfold lin3xs6_z_x07_four.qeLift. rewrite lin3i43_size.up_eq. unfold lin3e714_train.limit.
 assert (PKe:PK (level N)=2*P0K (level N)+2) by reflexivity.
 set (u:=lin3h94_tail.turnsLeftO true (S N) (S (S (S (S (lin3h05_origin.pairsO true (lin3h92_meter.lastTurnL (level N)))))))) in *.
 set (d:=lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true (lin3h92_meter.lastTurnL (level N)))))) in *.
 assert (U:u<=P0K (level N)+1) by lia. assert (D:d<=P0K (level N)+1) by lia. pose proof (Nat.mul_le_mono_r _ _ (PK (level N)+3) U) as M. rewrite PKe in *.
 rewrite Nat.pow_2_r. nia.
Qed.
Theorem exit_full N CR v : 9<=level N -> level N mod 4=1 -> 2*(8*level N+64)<=CR -> lin3x07_site.rootDatesV N CR -> LineStopK N KFull ->
 lin3xs6_z_x07_site.lineStopV N CR v (wid N) (S (lin3h92_meter.lastTurnL (level N))) lin3f27_link.FE (lin3xs6_z_x07_four.qeLift N+lin3e223_place.upperP (level N)+3).
Proof.
 intros K9 K41 Big RD (B & Toll & Fee). assert (K7:7<=level N) by (clear - K9;lia). pose proof (lin3xs6_z_x07_cross.date_gate N CR K7 RD) as FD.
 pose proof (lin3xb4_cap.marker_zeroL (level N) _ K7 Toll) as J0. pose proof (lin3xb4_cap.plain_rootL (level N) K7) as Pl.
 destruct (lin3h95_scale.root_lean (lin3e257_measured.lowD (level N) 3) (@lin3h15_e504_hist.due true (level N) 0) (level N) CR K7 eq_refl eq_refl eq_refl Pl (proj2 (lin3h70_root.bottom_readyL true (level N) K7)) Big) as (Cl & _).
 refine (lin3ya3_z_xs8_lstop.line_full_zero N CR v K7 RD K41 K9 B J0 Toll _).
 refine (lin3x92_scan.zero_fee _ _ CR _ _ Pl Cl _ _ _ J0 Toll Fee);[destruct RD as (_ & _ & _ & Late);clear - Late;lia|clear;lia|].
 exact (full_size N K9 K41 FD B).
Qed.
(* rests and passes of a kind *)
Section WidthS.
Context {wdt:Width}.
Definition restK (N:nat) (kd:lineKind) : Prop := forall src dst0:Q*tape,c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> LineStopK N kd -> exists dst,src -[tm]->+ dst /\ entryF N (N-2) dst.
Definition passK (kd:lineKind) (p:passTest) : Prop := forall N Q,9<=level N -> level N mod 4=1 -> lin3ya0_z_w48_c_y01g_num.turnT (level N) Q=true -> p (level N) Q=true -> LineStopK N kd.
Definition restsK (kd:lineKind) (rt:restTest) : Prop := forall N r,rt N r=true -> restK N kd /\ lin3ya0_z_w48_c_y01g_num.turnT (level N) (lQ r)=true /\ 9<=level N /\ level N mod 4=1.
Theorem lineK_sound kd p rt : passK kd p -> restsK kd rt -> lineSoundF (lineG p rt).
Proof.
 intros P R N t src dst0 St Run En H. destruct t as [r|r];cbn [lineG] in H;[|discriminate H]. apply lin3y03_num.both in H. destruct H as (A & B).
 destruct (R N r B) as (Go & Tu & K9 & K41). exact (Go src dst0 St Run En (P N _ K9 K41 Tu A)).
Qed.
Theorem orPK kd a b : passK kd a -> passK kd b -> passK kd (orP a b).
Proof. intros A B N Q K9 K41 Tu H. unfold orP in H. destruct (a (level N) Q) eqn:E;[exact (A N Q K9 K41 Tu E)|exact (B N Q K9 K41 Tu H)]. Qed.
Theorem orTK kd a b : restsK kd a -> restsK kd b -> restsK kd (orT a b).
Proof. intros A B N r H. unfold orT in H. destruct (a N r) eqn:E;[exact (A N r E)|exact (B N r H)]. Qed.
(* kinds 0 and 1 of lin3ya3_line are these *)
Theorem pass0 p : passSound 0 p -> passK KPass p. Proof. exact (fun H=>H). Qed.
Theorem rest0 rt : restSound 0 rt -> restsK KPass rt. Proof. exact (fun H=>H). Qed.
Theorem pass1 p : passSound 1 p -> passK KLift p. Proof. exact (fun H=>H). Qed.
Theorem rest1 rt : restSound 1 rt -> restsK KLift rt. Proof. exact (fun H=>H). Qed.
(* INSTANCES of KFull *)
Definition fullPass : passTest := fun k Q => (1<=?Q)%Z &&& lin3ya3_z_xs8_lband.fullLineT k Q &&& lin3ya0_z_y03_num.geT k Q lin3exe_zero.tollZC lin3exe_zero.tollZA &&& lin3ya0_z_y03_num.ltT k Q 40960 1.
Theorem full_pass : passK KFull fullPass.
Proof.
 intros N Q K9 K41 Tu H. unfold fullPass in H. apply lin3y03_num.both in H. destruct H as (H & Fee). apply lin3y03_num.both in H. destruct H as (B & Toll). apply lin3y03_num.both in B. destruct B as (Q1 & B). apply Z.leb_le in Q1.
 assert (K7:7<=level N) by (clear - K9;lia). pose proof (proj2 (lin3ya0_z_w48_c_y01g_num.turn_ok _ _ Tu)) as LZ.
 assert (Pk:(64<=lin3e83_law.pK (level N))%Z).
 { pose proof (proj1 (lin3e707_token.large_scale (level N) ltac:(clear - K9;lia))) as A. change (lin3e83_law.pK (level N)) with (Z.of_nat (P0K (level N))). clear - A. lia. }
 split;[exact (lin3ya3_z_xs8_lband.full_line_ok N Q K9 Tu B)|]. unfold lastValue. split.
 - apply (lin3ya0_z_y03_num.ge_ok _ Q K7 Q1) in Toll;[|vm_compute;discriminate|vm_compute;discriminate]. rewrite <-LZ,Nat2Z.id in Toll. unfold lin3exe_zero.tollZA,lin3exe_zero.tollZC in Toll. exact (lin3xb4_cap.toll_zeroL _ _ K7 Pk Toll).
 - apply (lin3ya0_z_y03_num.lt_ok _ Q K7 Q1) in Fee;[|vm_compute;discriminate|vm_compute;discriminate]. rewrite <-LZ,Nat2Z.id in Fee. exact (lin3xb4_cap.fee_capL (level N) (lin3h92_meter.lastTurnL (level N)) K7 Pk ltac:(clear - Fee;lia)).
Qed.
Theorem full_rest : restsK KFull lin3ya0_z_exe_zero.zeroBase.
Proof.
 intros N r T. assert (F:5<=N) by (pose proof T as T1;unfold lin3ya0_z_exe_zero.zeroBase,lin3xs6_z_ex6u_base.classT in T1;repeat rewrite lin3y01h_cap.lazy_and in T1;apply Nat.leb_le;tauto).
 destruct (lin3xg2_level.big N F) as (z & E). subst N.
 pose proof (lin3ya0_z_exe_zero.class_ok z r T) as Ck. pose proof (proj1 Ck) as (_ & K9 & M4 & _). split;[|exact (conj (proj1 (lin3ya0_z_exe_zero.roots z r T)) (conj (proj1 K9) M4))].
 intros src dst0 Start Run En (Fo & _). cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En. destruct (lin3exeb_level.five_of _ (proj1 K9) M4) as (s & Ep).
 destruct En as (lowa & lowb & hh & rc & cb & Out & Hand). destruct (lin3ya0_z_exe_zero.step_ok z r T) as (ES & ER). destruct (lin3ya0_z_exe_zero.ordinary_t z r T) as (T0 & RD).
 assert (E2:lin3ex6u_base.endZ r=(lQ r+1)%Z) by (unfold lin3ex6u_base.endZ;rewrite ES;reflexivity).
 pose proof (lin3ya0_z_exe_zero.size_t z r T) as Si. rewrite E2,ES in Si.
 pose proof (lin3w48_c_y01g_num.lifts_size_ok _ (S z) _ (lQ r) (lin3ex6u_base.startZ r) (lin3ya0_z_exe_zero.last_z z r T) (lin3ya0_z_exe_zero.start_z z r T) Si) as Sf.
 exact (lin3ya3_z_xs8_lline.line_from_full_zero lowa lowb (S (S z)) z s _ (lin3ex6u_base.lT r) _ hh rc cb _ _ _ _ _ _ _ _ _ 3 src dst0 (lin3ya0_z_exe_zero.class_low z) (proj1 (proj1 Ck)) (lin3ya0_z_exe_zero.low3 z r T) Ep K9
  (proj2 Ck) (lin3ya0_z_exe_zero.low1 z r T) (lin3ya0_z_exe_zero.low2 z r T) T0 RD (fun Q H=>proj2 (lin3ya0_z_exe_zero.room_s z r T) Q H) Fo (lin3ya0_z_exe_zero.zero_q z r T) (lin3ya0_z_exe_zero.gone_t z r T) (lin3ya0_z_exe_zero.toll_t z r T) (lin3ya0_z_exe_zero.fee_t z r T) Sf
  (lin3ya0_z_exe_zero.orbit_t z r T) (lin3ya0_z_exe_zero.shape_t z r T) (lin3ya0_z_exe_zero.count_t z r) (lin3ya0_z_exe_zero.rows_t z r T (lin3x32_line.slotFront (lin3ex6u_base.lT r))) (lin3ya0_z_exe_zero.last_t z r T _) (lin3ya0_z_exe_zero.grow_t z r T) Start Run Out Hand).
Qed.
Definition lineT2 : nat->anyLine->bool := lineG fullPass lin3ya0_z_exe_zero.zeroBase.
Theorem lineT2_line : lineSoundF lineT2. Proof. exact (lineK_sound KFull _ _ full_pass full_rest). Qed.
End WidthS.

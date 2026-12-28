(* 46 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_f84_kind d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e110_to_e766_turn e122_to_i44_rear e12_to_e12_place
 e134_to_i06_rear e137_to_e293_walk e206_to_e482_bill e206_to_e618_low e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate
 e225_to_e226_exit e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e27_to_e38_up e311_to_e525_entry e318_to_i23_rows
 e331_to_e709_stage e33_to_e108_tow e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e407_to_e490_ten
 e40_to_e273_merge e415_to_e415_join e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e494_to_h10_route e495_to_e498_short e516_to_e581_gate
 e540_to_e559_prefix e556_to_i44_tape e558_to_e583_call e572_to_e595_depth e573_to_e601_four e595_to_e595_mass e623_to_w03_size e702_to_xd9_head
 e724_to_xv5_poly e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e83_to_e105_model e84_to_e734_frozen e9_to_e16_pi f01_to_xw2_walk f10_to_f10_stage
 h17_to_x17_mark h90_to_h90_root i38_to_x03_budget r_to_t_count.
From L3 Require lin3f80_f26_generic lin3x75_tail.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation lv := lin3e34_tr.lvOf.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Notation slotRuns := lin3e729_slots.slotRuns.

Module lin3h69_blankG.
Import Znumtheory Zpow_facts.
Local Open Scope nat_scope.
Definition nextCase (s:lin3e626_kind.suffixKind) (rho e q:nat) (s':lin3e626_kind.suffixKind) (p':nat) :=
 (s=lin3e626_kind.DeathTrain /\ s'=lin3e626_kind.PlainB /\ p'+2=e+q+3) \/
 (s=lin3e626_kind.PlainB /\ Nat.even rho=true /\ s'=lin3e626_kind.DeathTrain /\ p'+2=e+q+1) \/
 (s=lin3e626_kind.PlainB /\ Nat.even rho=false /\ s'=lin3e626_kind.FrozenV /\ p'+2=e+q+3) \/
 (s=lin3e626_kind.FrozenV /\ Nat.even rho=true /\ s'=lin3e626_kind.PlainB /\ p'+2=e+q+3) \/
 (s=lin3e626_kind.FrozenV /\ Nat.even rho=false /\ s'=lin3e626_kind.DeathTrain /\ p'+2=e+q+3).
Lemma next_case kd sk pk t e1 q rho : lin3h62_rows.kindCase kd sk pk t e1 ->
 nextCase sk rho e1 q (lin3e626_kind.nextKind sk rho) (lin3e626_kind.nextSize sk pk q rho).
Proof.
 intro Cs. apply (lin3h61_kind.next_three sk pk q rho e1).
 destruct Cs as [(_ & A & B & _)|[(_ & A & B & _)|(_ & A & B & _)]];[left|right;left|right;right];exact (conj A B).
Qed.
End lin3h69_blankG.

Module lin3v20_mid.
Import Znumtheory Zpow_facts lin3e41_tow lin3e20_zone.
Local Open Scope nat_scope.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation rowP := lin3i25_sizes.rowP.
Local Notation profile := lin3e584_row.profile.
Local Notation liftP := lin3f27_fold.liftP.
Lemma lift_row C n : forall i, liftP n (rowP C i)=rowP C (n+i).
Proof.
 induction n as [|n IH];intro i;[reflexivity|].
 cbn [lin3f27_fold.liftP]. change (Pnx (rowP C i)) with (rowP C (S i)). rewrite IH. f_equal. lia.
Qed.
Lemma lift_row0 C n : liftP n C=rowP C n.
Proof. rewrite <-(Nat.add_0_r n) at 2. exact (lift_row C n 0). Qed.
Lemma top_scale ka : 7<=ka -> dP (dscG ka (S (ka-6)))=dP (profile ka (S (ka-7))).
Proof.
 intro K. rewrite lin3i34_ten.dsc_size,<-(lin3v17_line.lift_top ka (ka-7) (3+(ka-7)) ltac:(lia) eq_refl),lift_row0.
 f_equal. lia.
Qed.
Lemma far_window kd sk pk tt e1 C2 rho : lin3h62_rows.kindCase kd sk pk tt e1 ->
 let s:=lin3e626_kind.nextKind sk rho in let p:=lin3e626_kind.nextSize sk pk (S C2) rho in
 (forall one, s<>lin3e626_kind.Swept one) /\ C2+e1<=p<=C2+e1+2.
Proof.
 intros KC s p. pose proof (lin3h69_blankG.next_case kd sk pk tt e1 (S C2) rho KC) as NC. fold s p in NC.
 clearbody s p. split.
 - intros one E. subst s.
   destruct NC as [(_ & E0 & _)|[(_ & _ & E0 & _)|[(_ & _ & E0 & _)|[(_ & _ & E0 & _)|(_ & _ & E0 & _)]]]];discriminate E0.
 - destruct NC as [(_ & _ & E)|[(_ & _ & _ & E)|[(_ & _ & _ & E)|[(_ & _ & _ & E)|(_ & _ & _ & E)]]]];lia.
Qed.
End lin3v20_mid.

Module lin3x03_calls.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e221_loop lin3e223_place lin3h05_origin lin3h07_free lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow
 lin3e20_zone lin3e34_tr lin3e255_tick lin3e525_tick lin3h15_e505_step lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h17_prefix lin3h18_touch
 lin3h18_cycle lin3h20_cycle lin3h32_touch.
Local Open Scope nat_scope.
Section Visit.
Variable n:nat.
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation paidRoot D := (lv up (lin3e525_tick.afterCarry up (@due true (level n) (2*D+3))
  (@lin3h15_e504_class.writes true (level n) (2*D+3) (S (S D))) (@lin3h16_e507_seq.fee true (level n) D))).
Hypothesis K : 5<=ka.
Lemma root_payU (FbN:N) (R:list run) (D:nat) (w:list lev) (x:Z) (c:Q*tape) :
 @rootLimit true ka (2*D+3) -> @rowReady true ka D (rfd (D-2)) ->
 callAmount ka D (rfd (D-2))=x -> freeAtT n FbN R (2*D+3) (rowAt ka D w) c ->
 exists z, lin3h05_origin.freeAtO true n FbN R (2*D+3) z c /\
  lin3e661_stack.repaid 1 up (@due true ka (2*D+3)) z (Pnx up) x w [paidRoot D].
Proof.
 intros HW3 Y EA Free.
 pose proof Y as (Ri0 & Or & _).
 destruct (@lin3h18_call.call_row true ka D _ ltac:(clear - K;lia)
   HW3 Ri0 Or) as (h & F1).
 pose proof (lin3e526_child.old_ready _ _ _ _ _ _ (lin3e558_action.row_charged _ _ _ _ _ F1)) as H1.
 unfold rowAt,lin3h15_e505_step.line in Free. rewrite (@lin3h16_e512_turn.last_shape true) in Free. cbn [lin3h15_e505_step.frame] in Free.
 eexists. split;[exact Free|].
 refine (lin3e661_stack.row_back 0 (lin3e255_tick.root ka h h 3) _ _ _ _ _ _ _ _ _ _ H1 _).
 change (dP (lin3e255_tick.root ka h h 3)) with up.
 rewrite (lin3h32_touch.root_amount ka D (rfd (D-2)) ltac:(clear - K;lia)), EA.
 exact (lin3e661_stack.bottom _ _ _).
Qed.
Theorem root_carryU (FbN:N) (R T B:list run) (D:nat) (w pre post:list lev) (x:Z) (c:Q*tape) :
 roomAtO true n (2*D+3) ->
 @rootLimit true ka (2*D+3) -> @rowReady true ka D (rfd (D-2)) ->
 callAmount ka D (rfd (D-2))=x ->
 lin3e20_zone.runsZ (Pnx up) w R=lin3e20_zone.runsZ (Pnx up) pre B ->
 lin3e672_lean.walks (Pnx up) x pre B post T ->
 freeAtT n FbN R (2*D+3) (rowAt ka D w) c ->
 exists (dst:Q*tape), c -[tm]->+ dst /\ freeAtT n FbN T (S (2*D+3)) (paidRoot D::post) dst.
Proof.
 intros Room HW3 Y EA Sp Wk Free.
 destruct (root_payU FbN R D w x c HW3 Y EA Free) as (z & Fr0 & Pd).
 rewrite (@lin3h15_e525_plan.amount_at true) in Pd.
 destruct (lin3h81_walk.walk_paidO true n FbN (2*D+3) 1 _ R c (Pnx up) _ _ _ pre post B T
   ltac:(intros _;change (lin3e368_origin.origin true) with 1;clear;lia)
   Room Fr0 Pd Sp Wk)
   as (dst & Run & Fr).
 cbn [app] in Fr. rewrite <-(@lin3h15_e525_plan.amount_at true) in Fr.
 exists dst. exact (conj Run Fr).
Qed.
Theorem run_quiet (D t:nat) (FbN:N) (T:list run) (post:list lev) (c:Q*tape) :
 let Q:=2*(D+2)+t in let v:=@lin3x03_quiet.quietRow true ka (2*(D+2)) (startRow (D+2) (rfd D)) t in
 t<=3 -> (forall J,J<Q -> @rootLimit true ka J) -> (forall J,J<Q -> roomAtO true n J) ->
 @rowReady true ka D (rfd (D-2)) ->
 freeAtT n FbN T (S (2*D+3)) (paidRoot D::post) c ->
 exists dst, c -[tm]->* dst /\ freeAtT n FbN T Q (@lin3h15_e505_step.line true ka Q v post) dst /\
 lin3e505_clock.ordinary Q v /\ @lin3h15_e505_step.fundsAt true ka Q v /\
 lin3e544_head.solid up (@lin3h15_e504_class.writes true ka Q (lin3e259_index.markerAt 2 Q)).
Proof.
 cbv zeta. intros H Lims Rooms Y Fr.
 destruct (@lin3x03_quiet.quiet_bill true ka D _ post t
   ltac:(clear - K;lia) H Lims Y) as (Up & Bl & O3 & B3 & So).
 rewrite (@lin3h16_e512_turn.last_shape true) in Up. cbv beta iota in Up.
 match type of Up with _ = ?z1 =>
   assert (Fr2:freeAtT n FbN T (2*(D+2)) z1 c) end.
 { rewrite <-Up. replace (2*(D+2)) with (S (2*D+3)) by (clear;lia). exact Fr. }
 clear Fr Up.
 destruct (lin3h07_free.free_actionsO true n FbN T (2*(D+2)) t true 0 _ true _ c
   (Rooms (2*(D+2)+t-1) ltac:(clear;lia))
   (lin3h17_prefix.bills_ascent ka t _ _ _ Bl) Fr2) as (dst2 & Run2 & Far2).
 exists dst2. split;[exact Run2|]. split;[|exact (conj O3 (conj B3 So))]. exact Far2.
Qed.
End Visit.
End lin3x03_calls.

Module lin3x03_root.
(* Root states at the quiet turns and at refusal. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3h15_e504_hist lin3h16_e512_turn lin3h17_e546_gate
 lin3h18_cycle.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
(* the root's dates: it is seen from CR on, with first marker h, and can be kept at every later turn *)
Definition readyAt (n CR h:nat) : Prop :=
 lin3h05_origin.first_dateO true (level n)<=CR /\ (forall t,lin3e716_iter.canKeep (d0 n) (r0 n) (CR+t) (lin3e716_iter.savedCount (d0 n) (r0 n) CR h t)) /\ CR<lastTurnL (level n).
Definition refusedAt (n CR h:nat) (B:list run) (FbN:N) (c:Q*tape) : Prop :=
 let QL:=lastTurnL (level n) in exists (T:list run) (post:list lev),
  lin3h07_young.freeAtT n FbN T QL post c /\
  lin3e716_rear.kept (d0 n) (r0 n) QL (lin3e716_iter.savedCount (d0 n) (r0 n) CR h (QL-CR))
   T post (rearAfter (d0 n) (r0 n) CR h (QL-CR) B).
Definition atRefusalV (n CR:nat) (v0:lin3e257_budget.fields) (FbN:N) (X:list run) (c:Q*tape) : Prop :=
 refusedAt n CR (markerAt 2 CR) (slotRuns (dP (d0 n)) v0 X) FbN c.
Section Root.
Variables (n:nat) (m:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation paidRoot D := (lv up (lin3e525_tick.afterCarry up (@due true (level n) (2*D+3))
  (@lin3h15_e504_class.writes true (level n) (2*D+3) (S (S D))) (@lin3h16_e507_seq.fee true (level n) D))).
Local Notation DL := (2*m+4).
Variable t0 : nat.
Hypothesis T0 : t0<=3.
Local Notation CR := (2*(DL+2)+t0).
Local Notation rootRow := (@lin3x03_quiet.quietRow true ka (2*(DL+2)) (startRow (DL+2) (rfd DL)) t0).
Local Notation mR := (markerAt 2 CR).
Hypothesis K : 5<=ka.
Hypothesis Lim : forall Q, Q<CR -> @rootLimit true ka Q.
Hypothesis Room : forall Q, Q<CR -> lin3h05_origin.roomAtO true n Q.
Definition rootAtC (FbN:N) (T:list run) (post:list lev) (c:Q*tape) : Prop :=
  freeAtT n FbN T CR (@lin3h15_e505_step.line true ka CR rootRow post) c /\
  lin3e505_clock.ordinary CR rootRow /\ @lin3h15_e505_step.fundsAt true ka CR rootRow /\
  lin3e544_head.solid up (@lin3h15_e504_class.writes true ka CR mR).
Theorem root_quietC (FbN:N) (T:list run) (post:list lev) (c:Q*tape) :
 @rowReady true ka DL (rfd (DL-2)) ->
 freeAtT n FbN T (S (2*DL+3)) (paidRoot DL::post) c ->
 exists dst, c -[tm]->* dst /\ rootAtC FbN T post dst.
Proof.
 exact (lin3x03_calls.run_quiet n K DL t0 FbN T post c T0 Lim Room).
Qed.
End Root.
End lin3x03_root.

Module lin3x03_mid.
Import Znumtheory Zpow_facts lin3r_rules.
Local Open Scope nat_scope.
Definition cutDate (m t0:nat) : nat := 2*((2*m+4)+2)+t0.
Notation cutRow := (@lin3x03_quiet.cutRow true).
End lin3x03_mid.

Module lin3w09_root.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e20_zone lin3e525_tick lin3h17_e512_turn lin3h18_cycle.
Local Open Scope nat_scope.
Local Notation runsZ := lin3e20_zone.runsZ.
Section Call.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation DL := (2*m+4).
Local Notation paidRoot D := (lv up (lin3e525_tick.afterCarry up (@due true (level n) (2*D+3))
  (@lin3h15_e504_class.writes true (level n) (2*D+3) (S (S D))) (@lin3h16_e507_seq.fee true (level n) D))).
Definition callEnd (FbN:N) (X:list run) (c:Q*tape) : Prop :=
 exists (T:list run) (post:list lev),
  freeAtT n FbN T (S (2*DL+3)) (paidRoot DL::post) c /\ @rowReady true ka DL (rfd (DL-2)) /\ runsZ (Pnx up) post T=X.
Definition rootPart (CR:nat) (v0:lin3e257_budget.fields) : Prop :=
 forall (FbN:N) X (c:Q*tape), callEnd FbN X c -> exists dst,c -[tm]->* dst /\ lin3x03_root.atRefusalV n CR v0 FbN X dst.

End Call.
End lin3w09_root.

Module lin3xf3_amount.
(* At the last root date the third gap is nonnegative on either line. On the irregular line the amount is the input of the second row. *)
Import Znumtheory Zpow_facts lin3h15_base lin3e41_tow lin3h17_e557_band lin3e42_fast lin3e255_tick lin3e288_class lin3e41_fin lin3e39_inst lin3e38_fin
 lin3e259_index lin3e223_place lin3h16_e512_turn lin3h17_e512_turn lin3h17_e515_fund lin3h17_e546_cut lin3h17_e546_gate lin3h22_values lin3e230_cost
 lin3e288_reserve.
Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Theorem over_thirdL ka u : 4<=ka -> rootLimit ka (4*S (S u)+2) ->
 (0<=thirdGap (upperP ka) (far ka (2*S u+2) (refund ka (2*u+2))))%Z.
Proof.
 intros K L.
 assert (R:rich (upperP ka) (refund ka (2*u+2))).
 { apply (@lin3h18_call.refund_rich4 LINE_ ka (2*u+2) K). exact (prior_limit ka (2*(2*u+2)+3) (4*S (S u)+2) K ltac:(lia) L). }
 rewrite far_save.
 pose proof (@lin3h17_e557_band.actual_range LINE_ ka (2*(2*S u+2)) (2*S u+2) (4*S (S u)+2) K ltac:(lia) L
   ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as [A _].
 pose proof (@lin3h17_e557_band.actual_range LINE_ ka (2*(2*S u+2)+1) (S (2*S u+2)) (4*S (S u)+2) K ltac:(lia) L
   ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia)) as [_ B].
 pose proof (max_width _ (root_ok ka 0 0 0 ltac:(lia))) as M. change (4*M2K ka<=4^Z.of_nat (upperP ka))%Z in M.
 apply rich_gap;[exact (regA_PL ka 1 ltac:(lia))|exact R|exact A|lia].
Qed.
End Line.
Theorem over_amountL ka a b c u : 4<=ka -> @lin3h17_e546_gate.rootLimit true ka (4*S (S u)+2) ->
 lin3h18_touch.callAmount ka (2*u+4) (@lin3h17_e512_turn.refund true ka (2*u+4-2))=
 lin3e570_row.rowIn (lin3e41_fin.d3K ka a b c) (@lin3h22_values.amountAt true ka 0) u.
Proof.
 intros K L.
 rewrite <-(lin3i37_inst.amt_callG ka (2*u+4)).
 replace (2*u+4) with (2*S u+2) by lia. rewrite lin3h52_tower.amt_call.
 assert (L0:@lin3h17_e546_gate.rootLimit true ka (4*S (S 0)+2)) by (refine (@lin3h17_e546_cut.prior_limit true ka _ _ ltac:(lia) _ L);lia).
 pose proof (@lin3h20_adm.call_mass true ka u ltac:(lia) L) as A. pose proof (@lin3h20_adm.call_mass true ka 0 ltac:(lia) L0) as A0.
 rewrite core_mass in A,A0 by (clear - K;lia).
 apply (lin3h50_bridge.vL_inj lam3 (kap3K ka));[pose proof lin3h36_four.lam3_sixteen;(clear - H;lia)|].
 unfold lin3e570_row.rowIn. change (dlam (lin3e41_fin.d3K ka a b c)) with (lin3e39_inst.lamT 1). change (dkap (lin3e41_fin.d3K ka a b c)) with (lin3e39_inst.kapT ka 1).
 rewrite <-lin3e41_fin.lam3_T,<-lin3e41_fin.kap3K_T.
 rewrite lin3h50_bridge.vL_input,A,A0.
 pose proof (lin3h30_ladder.wt_add 0 u) as W. cbn [Nat.add] in W. rewrite W. ring.
Qed.
End lin3xf3_amount.

Module lin3c5_visit.
(* After the ten visits, the root at date 207 calls the second row, which pays at date 49. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e221_loop lin3e20_zone lin3e41_tow lin3e626_kind.
Section Line.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation overRow := lin3e570_chain.overRow.
Local Notation farK := lin3h61_kind.farK.
Local Notation RLk := (@lin3h17_e546_gate.rootLimit true).
Local Opaque lin3h22_values.amountAt.
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Local Notation returnFields := lin3e729_caller.returnFields.
Definition lastSecond d r := lin3f27_link.rowRuns d r 49 50 (returnFields d r 49).
Section Level.
Variable n : nat.
Local Notation ka := (level n).
Hypothesis K5 : 5<=ka.
Hypothesis Room : forall Q,Q<=207 -> lin3h05_origin.roomAtO true n Q.
Hypothesis Lim : RLk ka 207.
Variables (a0 b0 w0:nat).
Local Notation d2 := (lin3e41_fin.d3K ka a0 b0 w0).
Variable W : Z.
Hypothesis Rect2 : rowRect d2 W (amF ka) 48 24.
Hypothesis Mark2 : lin3e695_turn.markedFrom d2 (amK ka) 49.
Hypothesis Lined2 : lin3e695_drop.linedUp d2.
Hypothesis Toll2 : (lin3e227_upper.tollL (dP d2)<=lin3e570_row.rowPrice d2 (amK ka) 49)%Z.
Lemma lim_down Q : Q<=207 -> RLk ka Q.
Proof. intro H. exact (@lin3h17_e546_cut.prior_limit true ka _ _ ltac:(clear - K5;lia) H Lim). Qed.
Lemma root_call FbN sk1 pk1 z y (c:Q*tape) : overRow d2 (amK ka) 10 z y -> readyK ka 102 -> farK n FbN sk1 pk1 207 (rowK ka 102 z) c ->
 exists (R:list run) dst,c -[tm]->+ dst /\ suffix sk1 pk1=den R 0inf /\
  lin3w09_root.callEnd n 49 FbN (lastSecond d2 (amK ka) (runsZ (Pnx (dP d2)) y R)) dst.
Proof.
 intros (Pz & Vz & Tz) Rd (R & Suf & Fr).
 (* The last visit is the ordinary paid turn at date 49. *)
 pose proof (proj2 (lin3e732_parent.clock_keep d2 (amK ka) 49 z R Pz)) as Eq.
 rewrite Vz,Tz in Eq.
 pose proof (lin3i37_row.rect_viable d2 W (amF ka) 48 24 Rect2) as V.
 pose proof (lin3e318_three.middle_rapid ka a0 b0 w0 ltac:(clear - K5;lia)) as Rap.
 assert (Old:forall i,i<49 -> (lin3e570_row.rowPrice d2 (amK ka) i<=dM d2)%Z).
 { intros i I. apply (proj2 (lin3e570_block.price_bounds _ _ _
     (lin3ex6u_c_h50_bridge.rect_fund d2 W (amF ka) 48 24 Rect2 i
       ltac:(clear - I;lia) (Nat.Div0.div_le_mono i 48 2 ltac:(clear - I;lia))))). }
 pose proof (lin3e771_retry.paid_pass d2 (amK ka) 1 49 49 (runsZ (Pnx (dP d2)) y R)
   (lin3e729_row.ready_marked _ _ _ _ _ V eq_refl Rap Lined2 Mark2) Old (le_n _) Toll2) as Wk.
 pose proof (lin3xf3_amount.over_amountL ka a0 b0 w0 49 ltac:(clear - K5;lia)
   (lim_down 206 ltac:(clear;lia))) as Amt.
 destruct (lin3x03_calls.root_carryU n K5 FbN R _ _ 102 z [] [] _ c
   (Room 207 (le_n _)) Lim Rd Amt Eq Wk Fr) as (dst & Run & Out).
 exists R,dst. split;[exact Run|]. split;[exact Suf|].
 eexists _,[]. split;[exact Out|]. split;[exact Rd|].
 cbn [runsZ]. unfold lastSecond,lin3f27_link.rowRuns. reflexivity.
Qed.
End Level.
End Line.
End lin3c5_visit.

Module lin3v20_tail4.
Import lin3r_rules lin3h05_origin lin3e221_loop lin3e227_relay lin3e224_class.
Lemma large_line o n Q : first_dateO o (level n)<=Q ->
 largeExp (level n) (nextEight (indexO o Q+8)) (twoExtra (S (S (countO o Q)))).
Proof.
 intro L.
 apply correct_dateO in L. unfold largeExp,nextEight,twoExtra,indexO,countO. lia.
Qed.
End lin3v20_tail4.

Module lin3x03_tape.
Import Individual62 lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e331_unit lin3e714_reserve lin3e594_prefix lin3e725_tag
 lin3f10_guard lin3f27_link lin3h97_link lin3e714_train lin3i42_link lin3i03_meter lin3i44_pass.
Definition settle (fr:front) := match fr with FV=>FE | f=>f end.
Definition slack (fr:front) := match fr with FV=>1 | _=>0 end.
Definition enteredF (M:Z) m (fr:front) (q c:nat) (Rr:list run) (dst:Q*tape) : Prop :=
 metAt M m (stateG 9 (upperP (S m+2)) (fr,c)  q) (den Rr) dst.
Lemma entered_inst M m b q c Rr dst : enteredM M m b q c Rr dst -> enteredF M m (lin3i39_rows.entryFront b) q c Rr dst.
Proof. intro H. destruct b;exact H. Qed.
Theorem met_entered_frontF M m fr q c' d r u sc (B T:list run) (post:list lev) (src:Q*tape) :
 let P:=upperP (S m+2) in
 dP d=P -> 128<=P -> pricesFit d r u sc -> (c'=3 \/ (fr=F1 /\ c'=5)) -> 0<sc -> 64<=q -> q+slack fr+sc<=limit P ->
 runsZ P post T=trailRuns (lin3e594_prefix.passGaps d r u sc) B ->
 enteredF M m fr (q+slack fr) c' (runsZ P post T) src ->
 exists dst,src -[tm]->* dst /\ metAt M m (frontS 9 P (settle fr) (q+sc)) (den B) dst.
Proof.
 intros P Ed P0 [Len Tg] Cc Pos Q Lim W En. rewrite W in En. rewrite Ed in Tg.
 set (gs:=lin3e594_prefix.passGaps d r u sc) in *.
 refine (met_step M m _ _ _ (den B) src _ En).
 intros s H0.
 assert (Ok:gapsOKG (fr,c') (length gs)).
 { rewrite Len. destruct sc;[lia|]. destruct fr;try exact I. cbn. left. destruct Cc as [Cc|[Cc _]];[exact Cc|discriminate]. }
 destruct (gaps_G 9 P (fr,c') gs (q+slack fr) s ltac:(unfold rOK;lia) P0 Tg ltac:(lia) ltac:(rewrite Len;exact Lim) Ok H0)
   as (e & V & Me).
 rewrite Len in Me.
 do 2 eexists. exists e. split;[exact (trainM_ok _ _ _ V)|]. split.
 - unfold frontS. destruct sc as [|a];[lia|]. unfold stateG in Me.
   destruct Cc as [->|(-> & ->)];[destruct fr|];cbn [gapsG gapAdjG slack settle fst snd Nat.eqb] in *;
    match type of Me with lin3e714_reserve.margin _ _ _ _ ?x _ _ => replace x with (q+S a) in Me by lia end;exact Me.
 - rewrite trailRuns_den,markers. reflexivity.
Qed.
End lin3x03_tape.

Module lin3x07_site.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e221_loop lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Section V.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Definition passF (M:N->Z) (fr0:lin3f27_link.front) (qe:nat) : Prop :=
 forall (FbN:N) (Rr:list run) (c:Q*tape),
  lin3i39_tail.beforeShiftO true n FbN QL (den Rr 0inf) c ->
  exists (dst:Q*tape) c',c -[tm]->+ dst /\ (c'=3 \/ (fr0=lin3f27_link.F1 /\ c'=5)) /\
   lin3x03_tape.enteredF (M FbN) (S n) fr0 (qe+lin3x03_tape.slack fr0) c' Rr dst.
End V.
Definition rootDatesV n C : Prop :=
 (forall Q, Q<C -> @rootLimit true (level n) Q) /\ ~ @rootLimit true (level n) C /\
 lin3h68_root.rootFirstL true (level n) C /\ C<lastTurnL (level n).
End lin3x07_site.

Module lin3x07_short.
Import Znumtheory Zpow_facts lin3e35_kap lin3e221_loop lin3e227_relay lin3h05_origin.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Section Short.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Definition qeShort : nat := 3*PK ka+10+u2*(PK ka+3)+dd.
End Short.
End lin3x07_short.

Module lin3e718_paid.
Import Individual62 lin3r_rules lin3e223_place lin3e257_measured lin3e504_hist lin3e715_saved lin3e594_prefix.
Definition validMarks k u m :=
 let gs:=passGaps (lowD k 3) (due k 0) u m in
 length gs=m /\ Forall (taggedGap (upperP k)) gs.
End lin3e718_paid.

Module lin3e719_init.
Import Individual62 lin3e9_unit lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e223_place lin3e257_measured lin3e504_hist lin3e573_order
 lin3e669_origin lin3e671_law lin3e715_saved lin3e594_prefix lin3e259_index lin3e546_gate lin3e548_cut lin3e504_update lin3e718_paid lin3e530_ledger
 lin3e11_inv lin3e717_cap lin3e717_digits.
Local Opaque rootDate valueAt.
Lemma last_valid k C :
 let d:=lowD k 3 in let r:=due k 0 in let v:=C-1 in
 4<=k -> lin3e548_cut.firstOver k C -> 1<=C ->
 (valueAt d r v (markerAt 2 v)<=dM d)%Z.
Proof.
 intros d r v K F H.
 assert (J:markerAt 2 v<=v) by (unfold markerAt;pose proof (Nat.Div0.mul_div_le (v+1) 2);lia).
 unfold d,r. rewrite bottom_price by lia. unfold lin3h15_e504_update.mark. rewrite written_value by lia.
 exact (proj1 (limit_iff k v ltac:(lia)) (proj1 F v ltac:(unfold v;lia))).
Qed.
Theorem initial_marks k :
 let C:=rootDate k in 6<=k -> validMarks k C (markerAt 2 C).
Proof.
 intros C K. set (v:=C-1). set (d:=lowD k 3). set (r:=due k 0).
 pose proof (proj1 (room_digits k C 0 K (le_n _) (Nat.le_0_l _))) as Age.
 unfold clearanceExp in Age.
 pose proof (last_valid k C (lin3r_rules.le_4_6 _ K) (root_date k (lin3r_rules.le_4_6 _ K)) ltac:(lia)) as T. fold d r v in T.
 destruct (bottom_ready k (lin3r_rules.le_4_6 _ K)) as [[D [_ [B _]]] A].
 unfold validMarks,passGaps,gapsOf,saved,ledger,tagged. fold d r v.
 split;[rewrite !length_map,length_seq;reflexivity|].
 rewrite !Forall_map. apply Forall_forall. intros i I. apply in_seq in I.
 assert (M:i<=markerAt 2 v /\ markerAt 2 v<v).
 { unfold v,markerAt in *. pose proof (Nat.div_mod C 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound C 2 ltac:(lia)).
   pose proof (Nat.Div0.mul_div_le (C+1) 2).
   replace (C-1+1) with C by lia. lia. }
 change (taggedGap (upperP k) (Z.to_N (KR (upperP k)+4-3*valueAt d r v i))).
 apply tagged_price.
 - exact (regPL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold upperP,Pnx. lia.
 - split;[exact (floor_root k v i (lin3r_rules.le_4_6 _ K) ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r v i v (markerAt 2 v) D B ltac:(lia) ltac:(lia)
     (le_n _) (proj1 M)) (Z.le_trans _ _ _ T (proj1 (proj2 (proj2 (proj2 A)))))).
 - exact (marker_digit k v i (lin3r_rules.le_4_6 _ K) ltac:(lia)).
Qed.
End lin3e719_init.

Module lin3f18_sweep.
(* The three basic root choices give a retained row and the prices of its initial markers. *)
(* the root date and the one after lie before the last date *)
Import Individual62 lin3e9_unit lin3e35_kap lin3e41_tow lin3e257_measured lin3e259_index lin3e504_hist lin3e573_order lin3e653_find lin3e669_align
 lin3e669_origin lin3e670_initial lin3e671_law lin3e675_zero lin3e695_law lin3e695_low lin3e696_last lin3e696_return lin3e696_rise lin3e699_guard
 lin3e716_iter lin3e716_seed lin3e717_digits lin3e719_init.
Local Opaque rootDate valueAt lastTurn.
Lemma root_before k : 6<=k -> S (rootDate k)<lastTurn k /\ rootDate k<P0K k.
Proof.
 intro K. pose proof (lin3e696_room.room_past k _ K (root_date k (lin3r_rules.le_4_6 _ K))) as Rm.
 pose proof (proj1 (lin3e699_bound.turn_spec k K)) as Ts. pose proof (lin3f16_older.last_small k) as Ls. lia.
Qed.
Definition seedCase k u m :=
 let C:=rootDate k in let j:=markerAt 2 C in
 (rootFirst k C /\ u=C /\ m=j) \/
 (~rootFirst k C /\ rootFull k C /\ u=S C /\ m=j) \/
 (rootEmpty k C /\ u=S C /\ m=S j).
Lemma seed_keep k u m :
 let d:=lowD k 3 in let r:=due k 0 in let C:=rootDate k in
 4<=k -> seedCase k u m ->
 C<=u<=S C /\ forall t,canKeep d r (u+t) (savedCount d r u m t).
Proof.
 intros d r C K Case. unfold seedCase in Case. cbv zeta in Case. fold C in Case.
 pose proof (root_date k K) as F. fold C in F.
 destruct (bottom_ready k K) as [V A].
 pose proof (proj1 (proj2 (first_prefix k C K F))) as M.
 assert (Next:forall j,markerAt 2 C<=j<=S C ->
  forall t,canKeep d r (S C+t) (savedCount d r (S C) j t)).
 { intros j [P U]. destruct (root_next k C K F) as [W H].
   refine (keep_later d r (S C) j 0 V eq_refl A (bottom_long k C (S C) K F ltac:(lia))
    U _ H (root_later k C K F)).
   unfold fitsRow in *. fold d r in W. destruct W as [X|[X Y]];[left;lia|right;split;[lia|exact Y]]. }
 destruct Case as [(X & -> & ->)|[(_ & _ & -> & ->)|(_ & -> & ->)]].
 - destruct (first_initial k C K X) as [J H]. split;[lia|].
   exact (keep_later d r C _ 0 V eq_refl A (bottom_long k C C K F (le_n _))
     M J H (root_marks k C K F)).
 - split;[lia|apply Next;lia].
 - split;[lia|apply Next;lia].
Qed.
Lemma seed_tags k u m : 6<=k -> seedCase k u m ->
 lin3e725_tag.pricesFit (lowD k 3) (due k 0) u m.
Proof.
 intros K Case. pose proof (lin3r_rules.le_4_6 _ K) as K4.
 set (C:=rootDate k) in *. set (d:=lowD k 3). set (r:=due k 0).
 destruct (bottom_ready k K4) as [(D & _ & B & _) _].
 pose proof (proj1 (room_digits k C ((C+1)/2) K (le_n _) (le_n _))) as Age.
 unfold clearanceExp in Age. unfold seedCase in Case. cbv zeta in Case. fold C in Case.
 set (j:=markerAt 2 C) in *. assert (Ej:j=(C+1)/2) by (unfold j,markerAt;lia).
 destruct Case as [(_ & -> & ->)|[(NF & Y & -> & ->)|([Ev Z] & -> & ->)]].
 - exact (initial_marks k K).
 - destruct (full_last k C K4 Y) as [X|[_ E]];[contradiction|].
   refine (lin3e725_tag.tags_before d r C j (lin3i49_form.plain_root k K4) ltac:(lia) _). intros i I.
   destruct (boundary_spec (fun i=>(valueAt d r C i<=?AP (dP d))%Z) j) as (_ & _ & S3).
   change (boundary_at (fun i=>(valueAt d r C i<=?AP (dP d))%Z) j) with (rootLen k C) in S3.
   rewrite E in S3. exact (proj1 (Z.leb_le _ _) (S3 i I)).
 - refine (lin3e725_tag.tags_before d r C (S j) (lin3i49_form.plain_root k K4) ltac:(lia) _). intros i I.
   exact (Z.le_trans _ _ _ (mark_order d r C i C j D B ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) Z).
Qed.
End lin3f18_sweep.

Module lin3i09_seed.
Import Individual62 lin3e259_index lin3e695_law lin3e696_last.
Lemma full_first k C : C mod 2=0 -> rootFull k C -> rootFirst k C.
Proof.
 intros E H. left. unfold rootFull in H. cbv zeta in H. cbv zeta.
 assert (M:markerAt 2 C=C/2).
 { unfold markerAt. pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.div_mod (C+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
 rewrite M in H. exact H.
Qed.
End lin3i09_seed.

Module lin3v13_scan.
Import Arith List ZArith NArith Lia Individual62 ES_v3 lin3b2_rle lin3e41_tow lin3e108_l1 lin3e659_bound lin3e714_reserve lin3e714_train lin3e716_iter
 lin3e725_tag lin3e727_six lin3e93_sweep lin3i03_meter ListNotations.
Local Open Scope nat_scope.
Local Opaque wideMarker.
Definition endF mg P (tight:bool) y e :=
 if tight then margin mg (p4 P) KV 1 (S y) 3 e else funding mg false P y 3 e.
Definition tightAt := lin3f80_f26_generic.tightC.
Definition guardsV := lin3f80_f26_generic.rowGuards.
(* guardsV from the date facts, for any row and for the root row; the last date is any date with a visible marker *)
Theorem guards_from d r i u m t :
 lin3e664_prefix.viable d r -> dlam d=lin3e39_inst.lamT i -> (forall a,canKeep d r (u+a) (savedCount d r u m a)) -> 0<wideMarker d r (u+t) ->
 (forall v,pricesFit d r (S v) (wideMarker d r v)) -> pricesFit d r u m -> guardsV d r u m (S t).
Proof.
 intros V L Keep Last Tags T0 a A. destruct (lin3e725_visits.visits_from d r i u m t V L Keep Last Tags T0 a ltac:(lia)) as (H & J & F & G).
 split;[left;exact H|]. split;[exact J|]. split;[exact F|]. destruct G as [->|G];[right|left;left;exact G].
 split;[reflexivity|]. exact (lin3e725_visits.first_turn d r _ _ J).
Qed.
Theorem rewind_v d r u0 (Hrow:lin3h97_row.rowOK d r u0) mg u m t :
 let P:=dP d in
 (1<=mg)%Z -> u0<=u -> guardsV d r u m t ->
 forall (f:bool) w b s,64<=w -> w+t*(P+3)+m+1<=limit P+savedCount d r u m t ->
 funding mg f P w b s ->
 exists obj len e y,StepM s obj len e /\
  match t with
  | 0=>funding mg f P y b e
  | S a=>endF mg P ((match a with 0=>negb f | S _=>true end) && tightAt d r u m) y e
  end /\
  y+savedCount d r u m t=w+t*(P+3)+m /\
  forall B,den (rearAfter d r u m t B) 0inf=obj (den B 0inf).
Proof.
 intros P R U Can f w b s Q L A. destruct Hrow as (L0 & Ln & Hp & Hm & He).
 destruct (lin3f80_f26_generic.row_rewind true mg R d r u0 L0 Ln Hp Hm He u m t U Can f w b s Q ltac:(cbn [lin3f80_f26_generic.extraC];fold P;lia) A) as (o & l & e & y & Run & M & Y & D).
 exists o,l,e,y. split;[exact Run|]. split;[destruct t;exact M|]. split;[destruct t;cbn [lin3f80_f26_generic.extraC] in Y;fold P in Y;lia|exact D].
Qed.
(* the ends of rewind_v without its case split: front FE at size y, or FV one step later; rewind_front : from any front but FV; rewind_read : with the
   reading of what lies below the row (B), which grows by at most gr *)
Definition endsAt mg P y e := margin mg (p4 P) KE 1 y 3 e \/ margin mg (p4 P) KV 1 (S y) 3 e.
Lemma rewind_front d r u h t mg fr w b s : let P:=dP d in let y:=w+t*(P+3)+h in
 0<t -> lin3f10_guard.rOK mg -> lin3h97_row.rowOK d r u -> fr<>lin3f27_link.FV -> guardsV d r u h t -> 64<=w -> y+1<=limit P ->
 margin mg (p4 P) (lin3f27_link.fK fr) (match fr with lin3f27_link.F1=>0 | _=>1 end) (w+savedCount d r u h t) b s ->
 exists o l e,StepM s o l e /\ endsAt mg P y e /\ forall B,den (rearAfter d r u h t B) 0inf=o (den B 0inf).
Proof.
 intros P y T0 R0 Ok Nf Gd Lo Hi H. unfold y in *. clear y. destruct t as [|a];[lia|].
 assert (M:funding mg (match fr with lin3f27_link.F1=>true | _=>false end) P (w+savedCount d r u h (S a)) b s) by (destruct fr;[exact H|exact H|congruence]).
 destruct (rewind_v d r u Ok mg u h (S a) ltac:(unfold lin3f10_guard.rOK in R0;lia) (le_n u) Gd _ (w+savedCount d r u h (S a)) b s ltac:(lia) ltac:(fold P;lia) M) as (o & l & e & y & Run & E & Sz & De).
 fold P in Sz,E. replace y with (w+S a*(P+3)+h) in E by lia. exists o,l,e. split;[exact Run|]. split;[destruct (_ && _)%bool;[right|left];exact E|exact De].
Qed.
Theorem rewind_read d r u h t mg fr w b s (B:list run->list run) gr Post : let P:=dP d in let y:=w+t*(P+3)+h in
 0<t -> lin3f10_guard.rOK mg -> lin3h97_row.rowOK d r u -> fr<>lin3f27_link.FV -> guardsV d r u h t -> 64<=w -> y+1<=limit P ->
 margin mg (p4 P) (lin3f27_link.fK fr) (match fr with lin3f27_link.F1=>0 | _=>1 end) (w+savedCount d r u h t) b s ->
 (forall e,endsAt mg P y e -> exists o l e' q',StepM e o l e' /\ Post q' e' /\ y<=q'+1 /\ q'<=y+gr /\ forall T,den (B T) 0inf=o (den T 0inf)) ->
 exists o l e' q',StepM s o l e' /\ Post q' e' /\ y<=q'+1 /\ q'<=y+gr /\ forall T,den (rearAfter d r u h t (B T)) 0inf=o (den T 0inf).
Proof.
 intros P y T0 R0 Ok Nf Gd Lo Hi H Rd. destruct (rewind_front d r u h t mg fr w b s T0 R0 Ok Nf Gd Lo Hi H) as (o1 & l1 & e1 & Run1 & E & D1).
 destruct (Rd e1 E) as (o2 & l2 & e2 & q' & Run2 & M & A1 & A2 & D2). exists (fun T=>o1 (o2 T)),(l1+l2),e2,q'.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M|]. split;[exact A1|]. split;[exact A2|]. intro T. rewrite D1,D2. reflexivity.
Qed.
(* a reading with exact growth, in the form that rewind_read asks for *)
Lemma at_size s y gr (Post:nat->_->Prop) (D:_->Prop) : (exists o l e,StepM s o l e /\ Post (y+gr) e /\ D o) -> exists o l e q',StepM s o l e /\ Post q' e /\ y<=q'+1 /\ q'<=y+gr /\ D o.
Proof. intros (o & l & e & Run & M & De). exists o,l,e,(y+gr). split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|exact De]. Qed.
End lin3v13_scan.

Module lin3v15_mid.
Import Individual62 lin3e9_unit lin3e38_sz lin3e223_place lin3e257_measured lin3e27_geo lin3e93_sweep lin3e720_land lin3e722_price lin3e735_fee
 lin3e551_gap lin3e668_law lin3e257_gate lin3e42_fast lin3e548_cut lin3e504_hist lin3e259_index.
Local Opaque lam2.
Lemma two_gap_big k C :
 4<=k -> firstOver k C -> 12<=C -> C mod 4=2 ->
 let '(_,G,_,_):=slots k C in (65*p4 (upperP k)+4<=Z.of_N G)%Z.
Proof.
 intros K F L M. rewrite (lin3i09_slots.slots_two k C L M). cbv zeta.
 set (u:=S (finalCall C)). set (v:=launch u).
 assert (V:v+2=C /\ 4*u+7<C).
 { unfold v,u,launch,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 assert (M1:S (markerAt 2 v)=markerAt 2 (S v)).
 { unfold markerAt,v,launch. rewrite !Nat.sub_diag,!Nat.add_0_l.
   pose proof (Nat.div_mod (4*S (S u)+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (4*S (S u)+1) 2 ltac:(lia)).
   pose proof (Nat.div_mod (S (4*S (S u))+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S (4*S (S u))+1) 2 ltac:(lia)). lia. }
 assert (E:earlyPrice (upperP k) (outR (lowD k 3) (scaleR (lowD k 3) (lin3e504_hist.due k v)) (S (markerAt 2 v)))).
 { change (scaleR (lowD k 3) (lin3e504_hist.due k v)) with (lam2*lin3e504_hist.due k v+lin3e38_k2.kap2K k)%Z.
   rewrite <-(due_step k v ltac:(lia)),M1.
   exact (earlier k C (S v) K F ltac:(lia) ltac:(lia)). }
 destruct E as (Y0 & _).
 pose proof (regA_PL k 1 ltac:(lia)) as RA. change (RegA (upperP k)) in RA.
 pose proof (lin3e722_cap.og_full (upperP k) RA) as O. cbv zeta in O.
 pose proof (A_big (upperP k) (proj1 RA)) as Ab.
 unfold lin3e735_fee.middleFee. rewrite p4_eq.
 revert Y0 O Ab.
 generalize (outR (lowD k 3) (scaleR (lowD k 3) (lin3e504_hist.due k v)) (S (markerAt 2 v))),
  (lin3e27_merge.OGc (S (upperP k)) (KR (upperP k)) true),(4^Z.of_nat (upperP k))%Z.
 intros y o A Y0 O Ab. rewrite Z2N.id by nia. nia.
Qed.
End lin3v15_mid.

Module lin3v15_empty.
Import Individual62 lin3e9_unit lin3e38_sz lin3e38_lvl lin3e105_skel lin3e714_train lin3e546_gate lin3e504_update lin3e41_tow lin3e227_upper lin3e318_three
 lin3e525_tick lin3e570_row lin3e573_order lin3e9_inv lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e669_origin
 lin3e716_empty lin3e695_law lin3e696_last lin3e670_initial lin3e715_saved lin3e671_law lin3e720_land lin3e93_sweep.
Local Opaque valueAt rootDate.
Lemma mk_even C : C mod 2=0 -> markerAt 2 C=C/2.
Proof.
 intro E. unfold markerAt. pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.div_mod (C+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia.
Qed.
Local Transparent valueAt.
Lemma empty_not_first k C : 4<=k -> rootEmpty k C -> ~rootFirst k C /\ ~rootFull k C.
Proof.
 intros K [Ev X].
 assert (NF:~rootFirst k C).
 { intro F. destruct (bottom_ready k K) as [V A]. change (rapid (lowD k 3)) in A.
   rewrite (mk_even C Ev) in X.
   destruct F as [T|[Od _]];[|lia].
   cbv zeta in T. unfold rowPrice in T. unfold valueAt in X.
   change (upperP k) with (dP (lowD k 3)) in X.
   destruct A as (_ & _ & _ & _ & T0 & _). lia. }
 split;[exact NF|]. intro Fu. exact (NF (lin3i09_seed.full_first k C Ev Fu)).
Qed.
Local Opaque valueAt.
Definition emptySlot k : lin3e257_budget.fields :=
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 let '(n,G,_,b):=slots k C in (n,sixGap (dP d),Some (lin3e716_empty.extraPay d r C (markerAt 2 C) G),b).
Lemma hold_cap P (G:N) a :
 RegSz P -> (64*p4 P+4<=Z.of_N G)%Z -> (0<=a<=AP P)%Z ->
 (Z.of_N (lin3e288_reserve.hold P G a)=Z.of_N G-4+4*a-(KR P+tollL P) /\
  Z.of_N G-4-64*p4 P<=Z.of_N (lin3e288_reserve.hold P G a)<=Z.of_N G)%Z.
Proof.
 intros R Lo [A0 A1]. destruct (lin3f54_fee.cost_band P R) as [[C0 C1] _].
 pose proof (KR_R P R) as K. pose proof (UK_R P R) as U'. pose proof (AP_R P R) as Ap.
 pose proof (L_A P R) as L. pose proof (n_A P R) as N.
 unfold lin3e288_reserve.hold,gz. unfold tollL in *.
 revert Lo C0 C1 K U' Ap L N A0 A1.
 generalize (lin3d25_window.UoN P+lin3s6_kd.KdC P)%Z,(KR P),(AP P),(Z.of_N (lin3b1_jump.LpN P)),(4^Z.of_nat P)%Z,(p4 P),(Z.of_N G),(Z.of_nat P).
 intros u kr ap l x p g pp Lo C0 C1 K U' Ap L N A0 A1.
 rewrite Z2N.id by lia. split;lia.
Qed.
Lemma hold_res P (G:N) a :
 RegSz P -> (64*p4 P+4<=Z.of_N G)%Z -> (0<=a<=AP P)%Z ->
 lin3e105_skel.rN (lin3e288_reserve.hold P G a)=lin3e105_skel.rN G.
Proof.
 intros R Lo A. destruct (hold_cap P G a R Lo A) as [E _].
 destruct (lin3f54_fee.cost_band P R) as [_ Cm].
 apply Z.mod_divide in Cm;[|lia]. destruct Cm as [c Cm].
 unfold lin3e105_skel.rN. f_equal. apply N2Z.inj. rewrite !N2Z.inj_mod. change (Z.of_N 4) with 4%Z.
 rewrite E,Cm.
 replace (Z.of_N G-4+4*a-c*4)%Z with (Z.of_N G+(a-1-c)*4)%Z by ring.
 apply Z_mod_plus_full.
Qed.
Lemma top_value k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 4<=k -> (0<=valueAt d r C (markerAt 2 C))%Z.
Proof.
 intros C d r K. pose proof (root_date k K) as F. fold C in F.
 destruct (bottom_ready k K) as [V A]. change (rapid d) in A.
 assert (Mj:markerAt 2 C<S C).
 { pose proof (bottom_age k C K F). unfold markerAt. pose proof (Nat.Div0.mul_div_le (C+1) 2). lia. }
 assert (Lim:(dM d<valueAt d r C (markerAt 2 C))%Z).
 { pose proof (proj2 F) as NL. rewrite (limit_iff k C ltac:(lia)) in NL.
   unfold d,r. rewrite bottom_price by lia. unfold lin3h15_e504_update.mark. rewrite written_value by lia.
   apply Z.nle_gt. exact NL. }
 destruct A as (_ & _ & M0 & _). lia.
Qed.
Lemma extra_hold d r u m G :
 lin3e716_empty.extraPay d r u m G=lin3e288_reserve.hold (dP d) G (valueAt d r u m).
Proof. reflexivity. Qed.
Theorem empty_slots_zero k :
 let C:=rootDate k in
 4<=k -> rootEmpty k C -> 12<=C -> C mod 4=0 ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (emptySlot k) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (emptySlot k)=(lin3f27_link.FV,3).
Proof.
 intros C K E L M. pose proof (root_date k K) as F. fold C in F.
 pose proof (top_value k K) as X0. cbv zeta in X0. fold C in X0.
 destruct E as [_ X1].
 unfold emptySlot. cbv zeta. fold C. rewrite (lin3i20_kinds.slots_zero k C L M). cbv zeta.
 set (u:=S (finalCall C)).
 assert (V:4*u+7<C).
 { unfold u,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 pose proof (lin3i20_kinds.rich_tagged _ _ (lin3e724_origin.return_price k C u K F V)) as T.
 rewrite extra_hold. change (dP (lowD k 3)) with (upperP k).
 match type of T with lin3e715_saved.taggedGap _ ?g => set (G:=g) in * end.
 set (x:=valueAt (lowD k 3) (due k 0) C (markerAt 2 C)) in *.
 pose proof (regPL k 1 ltac:(lia)) as R. change (RegSz (upperP k)) in R.
 pose proof (lin3f54_fee.next_scale (upperP k)) as S4.
 pose proof (lin3e714_train.big_price (upperP k) ltac:(pose proof (proj1 R);lia)) as B.
 destruct T as [[G0 G1] Gr].
 assert (Lo:(64*p4 (upperP k)+4<=Z.of_N G)%Z) by lia.
 destruct (hold_cap (upperP k) G x R Lo (conj X0 X1)) as [_ [H0 H1]].
 pose proof (hold_res (upperP k) G x R Lo (conj X0 X1)) as Hr.
 split.
 - split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|].
   unfold lin3i42_link.feeRange. lia.
 - cbn [lin3i42_link.botG fst snd]. rewrite Hr,Gr. reflexivity.
Qed.
Theorem empty_slots_two k :
 let C:=rootDate k in
 4<=k -> rootEmpty k C -> 12<=C -> C mod 4=2 ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (emptySlot k) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (emptySlot k)=(lin3f27_link.F1,3).
Proof.
 intros C K E L M. pose proof (root_date k K) as F. fold C in F.
 pose proof (top_value k K) as X0. cbv zeta in X0. fold C in X0.
 destruct E as [_ X1].
 pose proof (lin3i09_slots.root_slots_two k C K F L M) as W.
 pose proof (lin3v15_mid.two_gap_big k C K F L M) as Lo.
 unfold emptySlot. cbv zeta. fold C.
 rewrite (lin3i09_slots.slots_two k C L M) in W,Lo |- *. cbv zeta in W,Lo |- *.
 destruct W as (_ & D4 & Ga & Pb & Ch & Rb).
 rewrite extra_hold. change (dP (lowD k 3)) with (upperP k).
 set (x:=valueAt (lowD k 3) (due k 0) C (markerAt 2 C)) in *.
 match type of Ga with lin3e722_place.priceA _ ?g => set (G:=g) in * end.
 pose proof (regPL k 1 ltac:(lia)) as R. change (RegSz (upperP k)) in R.
 destruct Ga as [[G0 G1] Gr].
 destruct (hold_cap (upperP k) G x R ltac:(lia) (conj X0 X1)) as [_ [H0 H1]].
 pose proof (hold_res (upperP k) G x R ltac:(lia) (conj X0 X1)) as Hr.
 split;[|reflexivity].
 split;[reflexivity|]. split;[reflexivity|].
 split;[|exact (conj Pb (conj Ch Rb))].
 split;[lia|]. rewrite Hr. exact Gr.
Qed.
Theorem empty_slots k :
 let C:=rootDate k in
 4<=k -> rootEmpty k C -> 12<=C ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (emptySlot k) /\
 (C mod 4=0 /\ lin3i42_link.botG (lin3f27_link.FE,3) (emptySlot k)=(lin3f27_link.FV,3) \/
  C mod 4=2 /\ lin3i42_link.botG (lin3f27_link.FE,3) (emptySlot k)=(lin3f27_link.F1,3)).
Proof.
 intros C K E L. pose proof E as [Ev _].
 assert (M:C mod 4=0 \/ C mod 4=2).
 { pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound C 4 ltac:(lia)).
   pose proof (Nat.div_mod C 2 ltac:(lia)). lia. }
 destruct M as [M|M].
 - destruct (empty_slots_zero k K E L M) as [A B]. exact (conj A (or_introl (conj M B))).
 - destruct (empty_slots_two k K E L M) as [A B]. exact (conj A (or_intror (conj M B))).
Qed.
End lin3v15_empty.

Module lin3v18_second.
Import lin3e573_order lin3e657_gap lin3e668_law lin3e41_tow lin3e9_unit lin3e34_tr lin3e671_law lin3e570_row.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gapAt := lin3e657_gap.gapAt.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation finalCall := lin3e668_law.finalCall.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Opaque rootDate.
Local Transparent lin3e570_row.rowPrice.
Lemma price_gap d r x :
 Z.to_N (KR (dP d)+4-3*rowPrice d r x)=gapAt d r (S x) (x/2).
Proof.
 unfold lin3e657_gap.gapAt,lin3e570_row.rowPrice,lin3e573_order.valueAt. rewrite Nat.sub_succ,Nat.sub_0_r. reflexivity.
Qed.
Local Opaque lin3e573_order.valueAt lin3e570_row.rowPrice.
Lemma horizon_final k : 6<=k -> horizonX k<=finalCall (rootDate k).
Proof. intro K. exact (proj1 (lin3e668_law.final_bounds k _ _ K (lin3e653_start.computed_second k K) (lin3e671_law.root_date k (lin3r_rules.le_4_6 _ K)))). Qed.
End lin3v18_second.

Module lin3v09_root.
Import lin3e221_loop lin3e540_touch lin3e20_asc lin3e570_row lin3e548_cut lin3e504_hist lin3e257_measured lin3e525_relay lin3e669_origin lin3e578_move
 lin3e34_tr lin3e672_lean lin3e548_count lin3e525_plan lin3e20_zone.
Local Opaque atDate lin3h15_e504_hist.due.
Lemma root_room n C :
 let k:=level n in 6<=k -> lin3e548_cut.firstOver k C -> lin3e525_relay.roomAt n C.
Proof.
 intros k K F. assert (Z0:0<C) by (pose proof (bottom_age k C (lin3r_rules.le_4_6 _ K) F);lia).
 pose proof (proj2 (ceiling_count n (C-1) ltac:(fold k;lia) (proj1 F (C-1) ltac:(lia)))) as Room.
 replace (S (C-1)) with C in Room by lia. exact Room.
Qed.
Lemma walk_tail C x w R pre B post T :
 runsZ C w R=runsZ C pre B -> walks C x pre B post T -> walks C x w R post T.
Proof.
 intros E W X G s m A F V l. unfold lin3e30_carry.WalkResult,Arr,denZ at 1. rewrite E. exact (W X G s m A F V l).
Qed.
Local Opaque walks.
Local Transparent atDate.
Lemma root_cash k C : 4<=k -> rowIn (lowD k 3) (lin3e504_hist.due k 0) C=atDate k C.
Proof. intro K. rewrite bottom_cash by exact K. rewrite amount_at. unfold atDate. reflexivity. Qed.
Local Opaque atDate.
Lemma root_room' n C :
 let k:=level n in 6<=k -> lin3e548_cut.firstOver k C -> lin3e525_relay.roomAt n C.
Proof.
 intros k K F. pose proof (root_room n C K F) as Rm.
 unfold lin3e525_relay.roomAt in Rm. unfold lin3e525_relay.roomAt. exact Rm.
Qed.
End lin3v09_root.

Module lin3x05_one.
Import lin3e549_bounds lin3r_rules lin3e671_law lin3e34_tr lin3e668_law.
Lemma root_large k : 6<=k -> 12<=rootDate k.
Proof.
 intro K. destruct (final_bounds k _ _ K (lin3e653_start.computed_second k K) (root_date k (lin3r_rules.le_4_6 _ K))) as [_ [J _]]. unfold callDate in J. lia.
Qed.
End lin3x05_one.

Module lin3e669_scan.
(* The scan of an odd root whose contact price is at most AP: any viable row whose gaps stay above 4100.  Its first part is what the scans of the three kinds
   of contact (highScan, midScan, shortScan) have in common. *)
Import Individual62 lin3e9_unit lin3e8_arith lin3e9_inv lin3e11_inv lin3e34_tr lin3e41_tow lin3e525_pass lin3e525_tick lin3e15_ucls lin3e38_sz
 lin3e570_row lin3e573_order lin3e594_prefix lin3e259_index lin3e669_align lin3e664_solid lin3e544_head lin3e530_ledger.
Local Opaque KR AP.
Theorem scan_core d r C (V:lin3e664_prefix.viable d r) (Gap:forall v,(dlo d<=v<=AP (dP d))%Z -> (4100<=KR (dP d)+4-3*v)%Z)
 (Odd:C mod 2=1) :
 let m:=markerAt 2 C in let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 (forall i,i<=m -> (dlo d<=valueAt d r C i<=AP P)%Z -> LandG (dcl d) P (Z.to_N (valueAt d r C i))) ->
 (valueAt d r C m<=AP P)%Z ->
 (LvD d /\ RegSz P /\ (forall v,dlo d<=v<=AP P -> 4100<=KR P+4-3*v)%Z /\ tested (dcl d) P (dlo d) (AP P) a rs /\ (0<=lastPaid P a rs)%Z) /\ lastPaid P a rs=valueAt d r C m /\
 removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros m P a rs Ld Cp. pose proof V as (D & Reg & Cap & Low). fold P in Gap.
 assert (MC:m<=C /\ 2*m<=C+1 /\ C<=2*m).
 { unfold m,markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
 set (x:=valueAt d r C m) in *.
 assert (XA:(x<=AP P)%Z) by exact Cp.
 assert (Now:forall i,i<=m -> (dlo d<=valueAt d r C i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r C i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r C i C m D Cap ltac:(lia) ltac:(lia) (le_n _) I) XA). }
 assert (Old:forall i,i<m -> (dlo d<=valueAt d r (C-1) i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r (C-1) i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r (C-1) i C m D Cap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) XA). }
 assert (B:Forall (fun v=>(dlo d<=v<=AP P)%Z) rs).
 { unfold rs,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. rewrite Forall_map,Forall_forall.
   intros i I. apply in_seq in I. exact (Old i ltac:(lia)). }
 assert (Sol:intact d r C m).
 { unfold intact,solid. eapply Forall_impl;[|exact B]. intros v Hv. exact (Gap v Hv). }
 destruct (solid_record d r C m D Sol (proj1 MC)) as [Last Rest]. fold P a in Last,Rest.
 assert (E:List.map gz (passGaps d r C m)=List.map (gOut (KR P)) rs).
 { unfold passGaps,gapsOf. fold P rs. rewrite List.map_map. apply List.map_ext_in. intros v Hv.
   rewrite Forall_forall in B. specialize (Gap v (B v Hv)). unfold gz,gOut. rewrite Z2N.id by lia. lia. }
 assert (NL:newL P a rs=trR (KR P) a (List.map gz (passGaps d r C m))) by (rewrite E;reflexivity).
 assert (LP:lastPaid P a rs=x).
 { unfold lastPaid. rewrite NL,trR_last. exact Last. }
 assert (RL:removelast (newL P a rs)=saved d r (S C) m).
 { rewrite NL,Rest. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged.
   replace (S C-1) with C by lia. reflexivity. }
 assert (Ne:newL P a rs<>[]).
 { rewrite NL. intro Z0. pose proof (trR_length (KR P) (List.map gz (passGaps d r C m)) a) as Len.
   rewrite Z0 in Len. discriminate. }
 assert (T:Forall (fun v=>(dlo d<=v<=AP P)%Z /\ LandG (dcl d) P (Z.to_N v)) (newL P a rs)).
 { rewrite (app_removelast_last 0%Z Ne). apply Forall_app. split.
   - rewrite RL. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged.
     replace (S C-1) with C by lia. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
     split;[exact (Now i ltac:(lia))|].
     exact (Ld i ltac:(lia) (Now i ltac:(lia))).
   - constructor;[|constructor]. change (last (newL P a rs) 0%Z) with (lastPaid P a rs). rewrite LP.
     split;[exact (Now m (le_n _))|].
     exact (Ld m (le_n _) (Now m (le_n _))). }
 split;[|split;[exact LP|split;[exact RL|]]].
 - split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact (conj B T)|].
   fold P a rs. rewrite LP. pose proof (Now m (le_n _)) as Xm. pose proof (proj1 V) as (_ & _ & _ & LO & _). fold x in Xm. lia.
 - unfold intact,solid,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. exact (Gap _ (Now i ltac:(lia))).
Qed.
End lin3e669_scan.

Module lin3i24_root.
Import lin3e20_zone lin3e525_tick lin3e223_place lin3e35_kap lin3e38_lvl lin3e668_law lin3e93_sweep lin3e557_fields lin3e720_land lin3e720_law lin3e722_place
 lin3e722_price lin3e724_save lin3e724_origin lin3e39_sz lin3e42_fast.
Lemma third_slots k C :
 let u:=S (finalCall C) in let P:=upperP k in
 4<=k -> 12<=C -> C mod 4=3 ->
 slots k C=(S (S (rootAge u)),sixGap P,Some (placed k u),Some (merged k u)).
Proof.
 intros u P K L H. rewrite (third_phase k C L H). fold u. unfold placed,merged. exact (request_fields k u K).
Qed.
Lemma third_facts k C :
 let u:=S (finalCall C) in let P:=upperP k in
 4<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=3 ->
 128<=P /\ lin3h97_link.pairOK P (placed k u) (merged k u).
Proof.
 intros u P K F L12 H.
 assert (R:RegA P) by exact (regA_PL k 1 ltac:(lia)).
 assert (D:P mod 4=0).
 { apply Nat.Lcm0.mod_divide. exists (PK k+2). unfold P,upperP,Pnx. lia. }
 assert (L:128<=P) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F1;change (976<=P) in F1;lia).
 destruct (three_prices k C K F L12 H) as (Xa & Yb & _).
 destruct (last_dates C L12 H) as (D2 & CE).
 assert (V:4*u+7<C).
 { clear -CE. unfold rootAge in CE. fold u in CE. lia. }
 pose proof (return_price k C u K F V) as Rich.
 destruct (saved_price P _ _ _ R D Xa Yb Rich) as [Pb Rb].
 split;[exact L|]. split;[exact (placement k C K F L12 H)|].
 split;[exact Pb|]. split;[exact (chPL k 1 ltac:(lia))|exact Rb].
Qed.
Local Opaque placed merged slots.
End lin3i24_root.

Module lin3v12_mid.
Import lin3e15_ucls lin3e41_tow lin3e276_trail lin3e35_cst lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3e9_unit lin3e11_inv
 lin3e20_asc lin3e20_zone lin3e27_merge lin3e27_law lin3e34_tr lin3e525_tick lin3e257_gate lin3e525_pass lin3e40_cross lin3e767_cross lin3e767_merge
 lin3e38_sz lin3e774_inside lin3e774_residue lin3e774_land.
Local Open Scope Z_scope.
Definition mergesAt d x :=
 let P:=dP d in let G:=(sixGap P-ue (dcl d))%N in
 forall a b, contactData P x G a b -> exists i m,merges P a b G i m /\ costData P x i m.
Lemma middle_at d x :
 LvD d -> RegSz (dP d) -> middle (dP d) x -> good (dP d) (dh d) (startT (dP d) x) -> mergesAt d x.
Proof. intros D R M Gd a b C. exact (middle_merge d x a b D R M Gd C). Qed.
Definition midScan d r rs :=
 let P:=dP d in let x:=lastPaid P r rs in
 LvD d /\ RegSz P /\ (forall v,dlo d<=v<=AP P -> 4100<=KR P+4-3*v) /\
 tested (dcl d) P (dlo d) (AP P) r rs /\
 0<=x /\ mergesAt d x /\
 x=outR d r (length rs).
Lemma mid_labels d r rs s n G :
 let P:=dP d in let L:=(6*lin3e0_fastphi.LpF P)%N in
 let x:=last (newL P r rs) 0 in let E:=(2*S P+2)%nat in
 midScan d r rs ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b h rho m,
 Crosses P s n G (gapsOf P rs++[L]) Bs a b h /\
 merges P a b h rho m /\
 left_labels P rs r s n Bs /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true /\
 psi (FE E tE) rho=128*4^Z.of_nat P*x+PEc (S P) (KR P) true.
Proof.
 intros P L x E (D & Reg & Gap & Paid & Hx & HM & _) S0 R.
 destruct (lin3xd0_row.cross_short d r rs s n G
     (conj D (conj Reg (conj Gap (conj Paid Hx)))) S0 R)
   as (Bs & a & b & HX & _ & CD & Labels).
 destruct (HM a b CD) as (rho & m & M & O & A).
 fold P in M,O,A. change (sixGap P) with L in M.
 assert (EP:PEof P=E) by (unfold PEof,E;lia). rewrite EP in A.
 exists Bs,a,b,(L-ue (dcl d))%N,rho,m.
 exact (conj HX (conj M (conj Labels (conj O A)))).
Qed.
End lin3v12_mid.

Module lin3x05_carry.
Import Individual62 lin3e38_sz lin3e41_tow lin3e223_place lin3e257_measured lin3e525_tick lin3e669_origin lin3e27_geo lin3e720_land lin3e668_law lin3e505_pay
 lin3e548_cut lin3e259_index lin3e549_fee lin3e549_second lin3e549_bounds lin3e595_mass lin3e557_fields lin3e507_seq lin3e570_row lin3e551_gap lin3e720_law
 lin3e38_k2 lin3e717_cap lin3x05_slot lin3e437_six lin3e554_source lin3e230_cost.
Lemma call_date C : 12<=C -> C mod 4=3 -> C=callDate (S (finalCall C)).
Proof.
 intros L M. unfold callDate,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Lemma pay_floor k C m : 4<=k -> m<=C -> 2<=C -> (0<=exitPay k C m)%Z.
Proof.
 intros K M L. rewrite <-(mark_out k _ _ ltac:(lia)),<-(bottom_price k _ _ ltac:(lia)). apply floor_root;lia.
Qed.
Lemma merged_far k u : 4<=k ->
 merged k u=@lin3h16_e512_turn.far false k (2*S u+2) (@lin3h17_e512_turn.refund false k (2*u+2)).
Proof.
 intro K. unfold merged. cbv zeta. rewrite (normal_refund k u K),(@lin3h17_e515_fund.far_save false).
 replace (rootAge u) with (2*S u+2) by (unfold rootAge;lia). reflexivity.
Qed.
Theorem over_amount k u :
 let P:=upperP k in let d:=rootAge u in
 6<=k -> firstOver k (callDate u) ->
 further P (exitPay k (callDate u) (S (S d))) (fee k d) (merged k u)=lin3e570_row.rowIn (secondD k) (initialUpper k) u.
Proof.
 intros P d K F. rewrite merged_far by lia. unfold P,d.
 replace (callDate u) with (2*(2*S u+2)+3) by (unfold callDate;lia).
 replace (rootAge u) with (2*S u+2) by (unfold rootAge;lia).
 rewrite (lin3e572_frame.input_second k).
 exact (regular_age k u ltac:(lia) (proj1 F (4*S (S u)+2) ltac:(unfold callDate;lia))).
Qed.
Theorem over_third k u :
 4<=k -> firstOver k (callDate u) -> (0<=thirdGap (upperP k) (merged k u))%Z.
Proof.
 intros K F. rewrite merged_far by exact K.
 exact (@lin3xf3_amount.over_thirdL false k u K (proj1 F (4*S (S u)+2) ltac:(unfold callDate;lia))).
Qed.
Theorem over_token k u :
 let P:=upperP k in let d:=rootAge u in
 4<=k -> lin3e257_div.token P (exitPay k (callDate u) (S (S d))) (fee k d)=(normalGap k (S u)+2)%Z.
Proof.
 intros P d K. pose proof (@lin3h20_admt.core_pays false k (S u) K) as H. cbv zeta in H.
 destruct H as (_ & B & C & D). unfold normalGap. rewrite Z.sub_add.
 unfold lin3e549_fee.fromRow,lin3e549_fee.trainAt. change (dP (lowD k 3)) with P.
 change (dlam (lowD k 3)) with lam2. change (dkap (lowD k 3)) with (lin3e38_k2.kap2K k).
 change (core0 k (S u)) with (@lin3h20_admt.core0 false k (S u)). rewrite B,C,D.
 replace (callDate u) with (2*(2*S u+2)+3) by (unfold callDate;lia).
 replace d with (2*S u+2) by (unfold d,rootAge;lia). reflexivity.
Qed.
Theorem slots_next k C :
 let u:=S (finalCall C) in
 12<=C -> C mod 4=3 -> slots k (S C)=(markerAt 2 (S C),Z.to_N (normalGap k (S u)),None,None).
Proof.
 intros u L M. unfold slots. cbv zeta. rewrite tail_phase by lia.
 replace (S C mod 4) with 0 by (pose proof (Nat.div_mod C 4 ltac:(lia));pose proof (Nat.div_mod (S C) 4 ltac:(lia));pose proof (Nat.mod_upper_bound (S C) 4 ltac:(lia));lia).
 rewrite (final_next C L M). fold u.
 assert (E:launch (S u)=S C).
 { pose proof (call_date C L M) as D. fold u in D. unfold callDate in D. unfold launch. clearbody u. lia. }
 rewrite E. reflexivity.
Qed.
End lin3x05_carry.

Module lin3x05_three.
(* The merge condition holds for every x >= 0 at the root's residue with 15 A <= 352 X, X = 4^P, A = 4 x + 12 P + 16. Three ranges: 15 A <= 112 X, the middle one
   (lin3x05_good.first_good) and from 8 X + 3 P + 12 on, where the head goes back to the edge of the block first (lin3e773_lower.retry_merge). *)
Import lin3r_rules lin3e41_tow lin3e570_row lin3e548_cut lin3e504_hist lin3e257_measured lin3e9_unit lin3e504_class lin3e323_land lin3e594_prefix
 lin3e664_solid lin3e669_origin lin3e669_align lin3e525_tick lin3e772_index lin3e34_tr lin3e38_sz lin3e15_ucls lin3e9_inv lin3e530_ledger lin3e259_index
 lin3e573_order lin3e35_hcr lin3e127_toti lin3v12_mid lin3e774_residue.
Local Opaque lin3h15_e504_hist.due AP.
Lemma retry_at_merges d x : LvD d -> RegSz (dP d) -> (x mod mZ (dh d)=dc d)%Z -> lin3e773_lower.retryPrice d x -> mergesAt d x.
Proof.
 intros D R Res Pr a b C.
 destruct (lin3e773_lower.retry_merge d x a b (sixGap (dP d)-ue (dcl d))%N [] [] a b D R Pr Res
   (lin3e20_asc.crosses_nil _ _ _ _ (proj1 C)) C) as (j & m & H & rho & v & (_ & _ & Run) & M & Cost).
 exists rho,v. split;[|exact Cost]. split.
 - exact (proj1 (proj2 (lin3e17_valb.mergeB_ok _ _ _ _ _ _ _ _ 4100%N 0inf 0inf M ltac:(clear;lia)))).
 - intros g l rr Hg. refine (evstep_progress_trans _ _ _ _ (Run l _) _).
   exact (proj2 (proj2 (lin3e17_valb.mergeB_ok _ _ _ _ _ _ _ _ g l rr M Hg))).
Qed.
Lemma edge_at k x : let d:=lowD k 3 in 4<=k -> (x mod mZ (dh d)=dc d)%Z -> (0<=x)%Z -> (15*chargeAt (dP d) x<=352*4^Z.of_nat (dP d))%Z -> mergesAt d x /\ (x<=AP (dP d))%Z.
Proof.
 intros d K Dg X0 Hi. destruct (bottom_ready k K) as [V _]. pose proof V as (D & Reg & _). fold d in D,Reg. split.
 - destruct (Z_le_gt_dec (15*chargeAt (dP d) x) (112*4^Z.of_nat (dP d))) as [L|L].
   + apply (retry_at_merges d x D Reg Dg). split;[exact X0|]. left. exact L.
   + destruct (Z_lt_le_dec (chargeAt (dP d) x) (8*4^Z.of_nat (dP d)+3*Z.of_nat (dP d)+12)) as [H|H].
     * assert (Mi:lin3e774_residue.middle (dP d) x) by (split;[exact (Z.gt_lt _ _ L)|exact H]).
       exact (middle_at d x D Reg Mi (lin3x05_good.first_good k x ltac:(lia) Dg Mi)).
     * apply (retry_at_merges d x D Reg Dg). split;[exact X0|]. right. split;[exact H|exact Hi].
 - rewrite (AP_R _ Reg). pose proof (pow4_L (dP d)) as E. rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
   pose proof (A_big _ Reg). pose proof (n_A _ Reg). unfold chargeAt in Hi. lia.
Qed.
Definition mergePrice k C :=
 let d:=lowD k 3 in let x:=valueAt d (lin3e504_hist.due k 0) C (markerAt 2 C) in
 C mod 2=1 /\ mergesAt d x /\ (x<=AP (dP d))%Z.
Lemma root_digit k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let m:=markerAt 2 C in
 4<=k -> lin3e548_cut.firstOver k C -> C mod 2=1 -> (valueAt d r C m mod mZ (dh d)=dc d)%Z /\ (0<=valueAt d r C m)%Z.
Proof.
 intros d r m K F Odd. pose proof (bottom_age k C K F) as Age.
 assert (MC:m<=C /\ 2*m<=C+1 /\ C<=2*m /\ 2*m=S C).
 { unfold m,markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). pose proof (Nat.div_mod C 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
 split.
 - unfold d,r. rewrite bottom_price by lia. exact (proj2 (marker_class k (S C) m ltac:(lia) ltac:(lia)) ltac:(lia)).
 - destruct (bottom_ready k K) as [V _]. fold d r in V. pose proof (floor_value d r C m V ltac:(lia)) as X.
   pose proof (proj1 V) as (_ & _ & _ & LO & _). lia.
Qed.
Lemma root_mid k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let m:=markerAt 2 C in
 let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 4<=k -> lin3e548_cut.firstOver k C -> mergePrice k C ->
 midScan d a rs /\ lastPaid P a rs=valueAt d r C m /\
 removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros d r m P a rs K F (Odd & Mg & XA). destruct (bottom_ready k K) as [V _]. fold d r in V.
 destruct (lin3e669_scan.scan_core d r C V (proj2 (proj2 (proj2 (proj2 (bottom_ledger k 3 ltac:(lia)))))) Odd (fun i I N=>bottom_land k C C i K F (le_n _) I N) XA)
   as ((D & Reg & Gap & T & X0) & LP & R). fold m P a rs in T,X0,LP,R.
 split;[|exact (conj LP R)]. split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact T|]. fold P a rs. rewrite LP in *.
 split;[exact X0|]. split;[exact Mg|]. unfold rs,saved,lin3e530_ledger.ledger. rewrite length_map,length_seq. reflexivity.
Qed.
End lin3x05_three.

Module lin3x05_site.
Import lin3r_rules lin3e548_cut lin3e504_hist lin3e257_measured lin3e696_return lin3e669_origin lin3e669_align lin3e259_index lin3e716_iter lin3e696_rise.
Local Opaque lin3h15_e504_hist.due.
Lemma next_any k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 4<=k -> lin3e548_cut.firstOver k C ->
 forall t,canKeep d r (S C+t) (savedCount d r (S C) (markerAt 2 C) t).
Proof.
 intros d r K F t. destruct (bottom_ready k K) as [V A]. destruct (root_next k C K F) as [W H].
 refine (keep_later d r (S C) (markerAt 2 C) 0 V eq_refl A (bottom_long k C (S C) K F ltac:(lia)) _ W H (root_later k C K F) t).
 unfold markerAt. pose proof (Nat.Div0.mul_div_le (C-0+1) 2). pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). lia.
Qed.
End lin3x05_site.

Module lin3x05_slotg.
Import Individual62 lin3e20_zone lin3e35_kap lin3e223_place.
Lemma quarter k : upperP k mod 4=0.
Proof. apply Nat.Lcm0.mod_divide. exists (PK k+2). unfold upperP,Pnx. lia. Qed.
End lin3x05_slotg.

Module lin3x05_guard.
Import Individual62 lin3e9_unit lin3e41_tow lin3e573_order lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e671_law.
Local Opaque rootDate valueAt.
Definition contact k := let C:=rootDate k in valueAt (lowD k 3) (due k 0) C (markerAt 2 C).
(* The occupied root, odd date C, read from date S C on.  The cap is asked of the marker C/2, the last one kept (half_early: it follows from the cap on
   the contact).  odd_tags : the gaps of the first visit fit. *)
Lemma odd_half C : C mod 2=1 -> markerAt 2 C=C/2+1 /\ C=2*(C/2)+1.
Proof.
 intro Odd. pose proof (Nat.div_mod_eq C 2). split;[|lia]. unfold markerAt. symmetry. apply (Nat.div_unique (C+1) 2 (C/2+1) 0);lia.
Qed.
Lemma half_early k : let C:=rootDate k in let d:=lowD k 3 in 6<=k -> C mod 2=1 -> (contact k<=AP (dP d))%Z -> (valueAt d (due k 0) C (C/2)<=AP (dP d))%Z.
Proof.
 intros C d K Odd XA. destruct (odd_half C Odd) as [Mh Hc]. destruct (bottom_ready k (lin3r_rules.le_4_6 _ K)) as [(D & _ & Cap & _) _].
 refine (Z.le_trans _ _ _ (mark_order d _ C (C/2) C (markerAt 2 C) D Cap _ _ (le_n _) _) XA);clear - Mh Hc;lia.
Qed.
Lemma odd_tags k : let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 6<=k -> C mod 2=1 -> (valueAt d r C (C/2)<=AP (dP d))%Z -> lin3e725_tag.pricesFit d r (S C) (markerAt 2 C).
Proof.
 intros C d r K Odd XA. destruct (odd_half C Odd) as [Mh Hc]. destruct (bottom_ready k (lin3r_rules.le_4_6 _ K)) as [(D & _ & Cap & _) _].
 rewrite Mh. apply lin3e725_tag.tags_before;[exact (lin3i49_form.plain_root k (lin3r_rules.le_4_6 _ K))|clear - Hc;lia|]. intros j Hj.
 refine (Z.le_trans _ _ _ (mark_order d r C j C (C/2) D Cap _ _ (le_n _) _) XA);clear - Hj Hc;lia.
Qed.
End lin3x05_guard.

Module lin3w08_flag.
Import lin3e27_geo lin3e36_res lin3e83_law.
Local Open Scope Z_scope.
Local Opaque Yq.
Lemma yq_line k i j a b y : (0<=4*Z.of_nat i-6-8*Z.of_nat (j-2)) ->
 Z.of_nat (j-2)=2+a+2*b -> 4*Z.of_nat i-6-8*Z.of_nat (j-2)=46+y+16*b -> 0<=a -> 0<=b -> 0<=y ->
 Yq k i j=1021^a*2^y*(Yq k 17 4*lam2^b).
Proof.
 intros P E1 E2 A B Y.
Local Transparent Yq.
unfold Yq.
Local Opaque Yq.
rewrite !p2_pow,E1. rewrite E1 in E2. rewrite E2.
 change (Z.of_nat (4-2)) with 2. change (4*Z.of_nat 17-6-8*2) with 46. change lam2 with (1021^2*2^16).
 rewrite (Z.pow_mul_l (1021^2) (2^16)),!Z.pow_add_r by lia. rewrite (Z.pow_mul_r 1021 2),(Z.pow_mul_r 2 16) by lia. ring.
Qed.
End lin3w08_flag.

Module lin3i44_route.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e137_cnt lin3e221_blocks lin3e368_origin lin3e36_res lin3e36_resK lin3e83_law lin3e35_kap
 lin3e227_relay lin3h05_origin lin3h94_tail lin3e223_cycle lin3i03_fold lin3i03_lead lin3i44_pass.
Theorem met_tail_entered o n Fb Q Rr c :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let i:=i0K ka+(a-2) in let b:=Nat.even u in
 Nat.even m=true -> leftCountO o m=1 ->
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 fitsK ka (pairBase ka o k+10) ->
 ~enables ka j d -> (4*2^pK ka<=3840*Yq ka i (2+d))%Z ->
 4<=u ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists dst q c',c -[tm]->+ dst /\
  q+3=PK ka+7+u*(PK ka+3)+d /\ (c'=3 \/ (b=true /\ c'=5)) /\
  enteredM (lin3e395_band.initial_width m Fb) m b q c' Rr dst.
Proof.
 intros ka m k j d a u i b Ev Lc L Count F Bad Full U4 H.
 pose proof H as (Gt0 & _).
 destruct (lin3x75_tail.tail_oneO_any o n Fb Q Rr c L Count F Bad H) as (s & x & mid & Run1 & Gt & Cd & Tl).
 fold ka k d a in Tl.
 assert (Facts:firstIndex o k=i0K ka+a /\ 2*k+4<=cntA m o).
 { destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
   pose proof L as L'. apply correct_dateO in L'.
   unfold a,trailIndexO,pairBase,firstIndex,k,pairsO,i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2). clear - Count H0 L' Nk k ka m;lia. }
 destruct Facts as (X & N).
 destruct (met_final_foldO o n Fb k a d _ Rr mid Ev Lc X N Tl) as (mid2 & Run2 & Fo).
 destruct (met_pass_frontO o n Fb k a d _ Rr mid2 Ev Lc Fo) as (mid3 & Run3 & Fr).
 destruct (met_pass_one _ o n Fb Q s x Rr mid3 Ev Lc L Count Gt Cd Bad Full U4 Fr) as (dst & q & c' & Run4 & Sz & Rc & En).
 exists dst,q,c'. split;[|exact (conj Sz (conj Rc En))].
 exact (evstep_progress_trans _ _ _ _ Run1 (progress_evstep_trans _ _ _ _ Run2 (evstep_trans _ _ _ _ Run3 Run4))).
Qed.
End lin3i44_route.

Module lin3x32_one.
Import lin3e83_law Znumtheory Zpow_facts lin3e35_kap lin3e36_res lin3e221_loop lin3e227_relay lin3h05_origin.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Section One.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation uu := (lin3h94_tail.turnsLeftO true (S n) kk).
Local Notation ii := (lin3e36_res.i0K ka+(lin3h94_tail.trailIndexO ka true kk-2)).
Definition oneBand : Prop := ~lin3e221_blocks.enables ka jj dd /\ (4*2^pK ka<=3840*Yq ka ii (2+dd))%Z.
Definition frontOne : lin3f27_link.front := lin3i39_rows.entryFront (Nat.even uu).
Definition qeOne : nat := PK ka+4+uu*(PK ka+3)+dd.
Theorem pass_oneF : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> oneBand ->
 lin3x07_site.passF n (wid n) frontOne qeOne.
Proof.
 intros Irr K FD (Bad & Full) FbN Rr c Bs.
 destruct (lin3v20_room.stop_room n Irr ltac:(lia)) as (Ev & Lc & Count & _ & Fit & _ & U4 & _).
 destruct (lin3i44_route.met_tail_entered true n FbN QL Rr c Ev Lc FD Count Fit Bad Full U4 Bs) as (dst & q & c' & Run & Sz & Rc & En).
 assert (Eq:q=qeOne) by (unfold qeOne;clear - Sz;lia). subst q.
 exists dst,c'. split;[exact Run|]. split.
 - destruct Rc as [E|[B E]];[left;exact E|right;split;[|exact E]]. unfold frontOne. rewrite B. reflexivity.
 - unfold frontOne. replace (lin3x03_tape.slack (lin3i39_rows.entryFront (Nat.even uu))) with 0 by (destruct (Nat.even uu);reflexivity).
   rewrite Nat.add_0_r. exact (lin3x03_tape.entered_inst _ _ _ _ _ _ _ En).
Qed.
End One.
Lemma turns_step n a : 9<=level n -> level n mod 4=1 -> a<=2 ->
 lin3h94_tail.turnsLeftO true (S n) (a+lin3h05_origin.pairsO true (lastTurnL (level n)))=
 lin3h94_tail.turnsLeftO true (S n) (S (S (lin3h05_origin.pairsO true (lastTurnL (level n)))))+(2-a).
Proof.
 intros K Irr A. destruct (lin3v20_room.stop_room n Irr ltac:(lia)) as (_ & Lc & _ & Rm & _).
 revert Rm. generalize (lin3h05_origin.pairsO true (lastTurnL (level n))). intros h Rm.
 destruct (lin3h94_tail.turns_specO true (S n) (a+h) ltac:(lia)) as (_ & E1).
 destruct (lin3h94_tail.turns_specO true (S n) (S (S h)) ltac:(lia)) as (_ & E2).
 rewrite Lc in E1,E2. lia.
Qed.
Theorem size_one n : 9<=level n -> level n mod 4=1 -> qeOne n=lin3x07_short.qeShort n.
Proof.
 intros K Irr. pose proof (turns_step n 0 K Irr ltac:(lia)) as E. cbn [Nat.add Nat.sub] in E.
 unfold qeOne,lin3x07_short.qeShort. rewrite E. clear E. ring.
Qed.
End lin3x32_one.

Module lin3x32_band.
Import lin3e36_res lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
Local Open Scope Z_scope.
Local Opaque pK Yq lastTurnL.
Lemma yq_two k i t : 0<=4*Z.of_nat i-6-8*Z.of_nat (t-2) -> Yq k (i+2) t=256*Yq k i t.
Proof.
 intro E.
Local Transparent Yq.
unfold Yq.
Local Opaque Yq.
rewrite !lin3e83_law.p2_pow.
 replace (4*Z.of_nat (i+2)-6-8*Z.of_nat (t-2)) with ((4*Z.of_nat i-6-8*Z.of_nat (t-2))+8) by lia.
 rewrite Z.pow_add_r by lia. change (2^8) with 256. ring.
Qed.
Theorem line_one_band n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat -> 0<y -> 4*2^pK k<=15*y -> lin3x32_one.oneBand n.
Proof.
 intros k Q y K FD Y B. unfold lin3x32_one.oneBand. fold k. fold Q.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 assert (Ea:(lin3e36_res.i0K k+(lin3h94_tail.trailIndexO k true (pairsO true Q)-2)+2=nextEight (indexO true Q+8))%nat).
 { pose proof FD as L. apply correct_dateO in L.
   unfold lin3h94_tail.trailIndexO,pairBase,firstIndex,pairsO,nextEight,indexO,lin3e36_res.i0K in *.
   pose proof (Nat.Div0.mul_div_le k 2) as H. clear - L H K. cbn [origin] in *. lia. }
 set (ii:=(lin3e36_res.i0K k+(lin3h94_tail.trailIndexO k true (pairsO true Q)-2))%nat) in *.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 split.
 - rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite U. clear - Y B. generalize dependent (2^pK k). intros. lia.
 - assert (S1:Yq k i (2+t)=256*Yq k ii (2+t)).
   { rewrite <-Ea. apply yq_two. clear - Ea Ei Et. lia. }
   change (Yq k i (2+t)) with (amount k i t) in S1. rewrite U in S1.
   revert S1 B. generalize (Yq k ii (2+t)) (2^pK k). clear. intros. lia.
Qed.
End lin3x32_band.

Module lin3x08_tick.
Import lin3e41_tow lin3e257_measured lin3e9_unit lin3e103_asc lin3e323_land lin3e577_tick lin3e34_tr lin3e672_lean lin3e15_ucls lin3e259_index lin3e573_order.
Local Opaque lin3h15_e504_hist.due AP.
Local Notation dueL b k Q := (@lin3h15_e504_hist.due b k Q).
Local Notation firstOverL := lin3h68_root.firstOverL.
Lemma bottom_landL (b:lin3h15_base.Line) k C Q i :
 let d:=lowD k 3 in let r:=dueL b k 0 in
 7<=k -> firstOverL b k C -> C<=Q -> i<=markerAt 2 Q ->
 (dlo d<=valueAt d r Q i<=AP (dP d))%Z ->
 LandG (dcl d) (dP d) (Z.to_N (valueAt d r Q i)).
Proof.
 intros d r K F L J B.
 pose proof (lin3h70_root.bottom_ageL b k C ltac:(lia) F). pose proof (Nat.Div0.mul_div_le (Q+1) 2).
 unfold markerAt in J. destruct (bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & Act & _).
 apply Act;[|exact B].
 unfold d,r. rewrite lin3h70_root.bottom_priceL by lia.
 exact (proj2 (@lin3h15_e504_class.marker_class b k (S Q) i ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
Lemma goes_walk P r z w R : goesUp P r z w -> walks P r z R w R.
Proof. intros H X G s n S0 E B. exact (lin3e103_asc.ascR_WR P s n G z (Z.to_N X) w (H X s n G S0 E B) R). Qed.
End lin3x08_tick.

Module lin3x08_ready.
Import Znumtheory Zpow_facts lin3r_rules lin3e35_kap lin3e221_loop lin3h15_e504_hist lin3h15_e504_update lin3e41_tow lin3h15_base lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Definition rootReady (n C:nat) : Prop := lin3x03_root.readyAt n C (markerAt 2 C).
Lemma ready_ordinary n C : 5<=level n -> lin3x07_site.rootDatesV n C -> rootReady n C.
Proof.
 intros K (Lim & Over & First & Late). split;[exact (lin3x03_site.date_early n C K Lim Over)|].
 split;[exact (lin3x03_site.root_keepU n C K Lim Over First)|exact Late].
Qed.
Lemma spentL (b:lin3h15_base.Line) k C :
 let d:=lin3e257_measured.lowD k 3 in let r:=@lin3h15_e504_hist.due b k 0 in
 7<=k -> lin3h68_root.firstOverL b k C -> (dM d<lin3e573_order.valueAt d r C (markerAt 2 C))%Z.
Proof.
 intros d r K H. unfold d,r. rewrite lin3h70_root.bottom_priceL by (clear - K;lia).
 assert (M:markerAt 2 C<S C) by (unfold lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2) as X;clear - X;lia).
 unfold lin3h15_e504_update.mark. rewrite (@lin3h15_e504_hist.written_value b) by (first [exact M|clear - K;lia]).
 apply Z.nle_gt. intro N. apply (proj2 H).
 exact (proj2 (@lin3h17_e546_gate.limit_iff b k C ltac:(clear - K;lia)) N).
Qed.
(* Above the minimum marker the first row still fits. All later markers are independent of h. *)
Theorem ready_between n C h : 7<=level n -> lin3h68_root.firstOverL true (level n) C ->
 S C<lastTurnL (level n) -> S C/2<=h<=S C -> lin3x03_root.readyAt n (S C) h.
Proof.
 intros K F Late [Lo Hi]. set (k:=level n) in *.
 destruct (lin3h70_root.bottom_readyL true k (ltac:(clear - K;lia))) as [V Rap].
 pose proof (lin3h70_root.bottom_ageL true k C ltac:(clear - K;lia) F) as Age.
 assert (M:markerAt 2 C<=C).
 { unfold lin3e259_index.markerAt. unfold lin3h15_base.first_date in Age. change (@lin3h15_base.irr true) with true in Age.
   pose proof (Nat.Div0.mul_div_le (C+1) 2) as X. clear - X Age. lia. }
 assert (H:(lin3e227_upper.tollL (dP (lin3e257_measured.lowD k 3))<=lin3e570_row.rowPrice (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) (S C))%Z).
 { change (lin3e227_upper.tollL (dP (lin3e257_measured.lowD k 3))<=lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) (S C) (S C/2))%Z.
   replace (S C/2) with (markerAt 2 C) by (unfold lin3e259_index.markerAt;rewrite Nat.add_1_r;reflexivity).
   exact (lin3e696_rise.large_next _ _ C _ V Rap ltac:(change (50<=68317413376)%Z;lia) M (spentL true k C K F)). }
 pose proof (proj2 (lin3e695_edge.first_iff _ _ (S C) V Rap) H) as Fit.
 pose proof (lin3e695_edge.forced_fit _ _ _ Rap Fit) as Force.
 split.
 { clear - Age. unfold lin3h15_base.first_date in Age. change (@lin3h15_base.irr true) with true in Age. fold k. lia. }
 split;[|exact Late].
 refine (lin3e716_iter.keep_later (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) (S C) h 0 V eq_refl Rap _ Hi _ Force _).
 - intros v i L J B. refine (lin3x08_tick.bottom_landL true k C v i K F ltac:(clear - L;lia) _ B).
   unfold lin3e259_index.markerAt. exact (Nat.le_trans _ _ _ J (Nat.Div0.div_le_mono (S C) (v+1) 2 ltac:(clear - L;lia))).
 - unfold lin3e675_zero.fitsRow in Fit |- *. cbv zeta in Fit |- *.
   destruct Fit as [Y|[Y P]];[left;clear - Lo Y;lia|right;split;[clear - Lo Y;lia|exact P]].
 - intros Q j L J. pose proof (Nat.Div0.mul_div_le (S C) 2) as X.
   rewrite lin3h70_root.bottom_priceL by (clear - K;lia).
   exact (proj2 (@lin3h15_e504_class.marker_class true k (S Q) j ltac:(clear - K;lia) ltac:(clear - X J L;lia)) ltac:(clear - X J L Age;lia)).
Qed.
Lemma ready_min n C : 7<=level n -> lin3h68_root.firstOverL true (level n) C ->
 S C<lastTurnL (level n) -> lin3x03_root.readyAt n (S C) (S C/2).
Proof.
 intros K F Late. apply (ready_between n C _ K F Late).
 split;[apply le_n|apply Nat.Div0.div_le_upper_bound;lia].
Qed.
Lemma ready_after n C : 7<=level n -> lin3h68_root.firstOverL true (level n) C ->
 S C<lastTurnL (level n) -> rootReady n (S C).
Proof.
 intros K F Late. apply (ready_between n C _ K F Late).
 unfold lin3e259_index.markerAt. change (2-2) with 0. rewrite Nat.add_0_l.
 split;[apply Nat.Div0.div_le_mono;lia|pose proof (Nat.Div0.mul_div_le (S C+1) 2);lia].
Qed.
End lin3x08_ready.

Module lin3x08_root.
Import Znumtheory Zpow_facts lin3e673_free lin3r_rules lin3b2_rle lin3e221_loop lin3e223_place lin3h05_origin lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow
 lin3e20_zone lin3e34_tr lin3h15_e505_clock lin3e505_clock lin3h15_e505_step.
Local Open Scope nat_scope.
Local Notation kept := lin3e716_rear.kept.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootReady := lin3x08_ready.rootReady.
Section Ready.
Variables (n:nat) (C:nat) (v:lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation QL := (lastTurnL ka).
Hypothesis K : 5<=ka.
Hypothesis RR : rootReady n C.
Definition onReady (FbN:N) : lin3e636_ports.visitState := fun R u z c => C<=u /\ freeAtT n FbN R u z c.
Lemma ready_split (FbN:N) : lin3e666_tail.flexible up (onReady FbN).
Proof.
 intros R j z c T w [L H] E. exact (conj L (lin3x03_site.free_split n FbN R j z c T w H E)).
Qed.
Theorem ready_walks (FbN:N) : lin3h05_origin.first_dateO true ka<=C -> lin3e674_clock.walkingVisits (dP d0) (lin3e570_row.rowIn d0 r0) QL (onReady FbN).
Proof.
 intros Early R j t c w T B [L H] Act.
 rewrite lin3h70_root.bottom_cashL in Act by (clear - K;lia).
 rewrite (@lin3h15_e525_plan.amount_at true) in Act.
 assert (FD:lin3h05_origin.first_dateO true ka<=j) by (exact (Nat.le_trans _ _ _ Early L)).
 destruct (lin3e673_free.walk_budgetO true n FbN R j t c T w FD
   (lin3x03_budget.budget_beforeU n j K ltac:(clear - FD;lia) B) H Act) as (dst & Run & Fr).
 exists dst. split;[exact Run|]. split;[clear - L;lia|exact Fr].
Qed.
Theorem to_refusal m (FbN:N) T z c B :
 lin3x03_root.readyAt n C m -> freeAtT n FbN T C z c -> kept d0 r0 C m T z B ->
 exists dst,c -[tm]->* dst /\ lin3x03_root.refusedAt n C m B FbN dst.
Proof.
 intros (Early & Keep & Late) Far Old.
 destruct (lin3h70_root.bottom_readyL true ka K) as [V Rap].
 destruct (lin3e716_iter.run_kept (onReady FbN) d0 r0 C m T _ c _ QL (QL-C) (ready_split FbN) (ready_walks FbN Early) V Rap
   (lin3e695_base.root_lined ka (PeanoNat.Nat.lt_le_incl _ _ K)) Keep (conj (le_n _) Far) Old ltac:(clear - Late;lia)) as (T' & w & dst & Run & [_ At] & End).
 replace (C+(QL-C)) with QL in At,End by (clear - Late;lia).
 exists dst. split;[exact Run|]. exists T',w. exact (conj At End).
Qed.
Theorem ready_refusal (FbN:N) (T:list run) (post:list lev) (c:Q*tape) X : 0<C ->
 lin3e505_clock.ordinary C v ->
 lin3e664_solid.intact d0 r0 C (markerAt 2 C) ->
 freeAtT n FbN T C (@lin3h15_e505_step.line true ka C v post) c ->
 runsZ (Pnx up) post T=X ->
 exists dst,c -[tm]->* dst /\ lin3x03_root.atRefusalV n C v FbN X dst.
Proof.
 intros C0 O So Far W0.
 assert (W:lin3e594_prefix.saved d0 r0 C (markerAt 2 C)= @lin3h15_e504_class.writes true ka C (markerAt 2 C)).
 { apply lin3h90_root.bottom_writesL;[clear - K;lia|exact C0]. }
 assert (Old:kept d0 r0 C (markerAt 2 C) T (@lin3h15_e505_step.line true ka C v post) (slotRuns (dP d0) v (runsZ (Pnx up) post T))).
 { split;[exact So|]. revert O. destruct v as [[[mm G] a] b]. intro O.
   pose proof (proj2 O) as Y. change (mm=markerAt 2 C) in Y. subst mm.
   unfold lin3e594_prefix.passGaps. rewrite W. unfold lin3h15_e505_step.line,lin3h15_e505_step.frame,lin3e729_slots.slotRuns.
   cbn [lin3e34_tr.lvOf lin3e20_zone.runsZ]. rewrite lin3e323_base.split_trail. reflexivity. }
 rewrite W0 in Old. exact (to_refusal _ FbN T _ c _ RR Far Old).
Qed.
End Ready.
End lin3x08_root.

Module lin3x10_root.
Import Znumtheory Zpow_facts lin3e673_free lin3r_rules lin3e221_loop lin3e223_place lin3h05_origin lin3h15_e504_hist lin3h15_e525_plan lin3e34_tr lin3h15_base.
Local Open Scope nat_scope.
Local Notation kept := lin3e716_rear.kept.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due true (level n) 0).
Section G.
Variables (n:nat) (C:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d0 := (low n).
Local Notation r0 := (seed n).
Hypothesis K : 7<=ka.
Theorem over_refusal m B (FbN:N) T z c w Y :
 lin3x03_root.readyAt n (S C) m ->
 lin3h05_origin.first_dateO true ka<=C -> freeAtT n FbN T C z c ->
 lin3e672_lean.walks up (@lin3h15_e504_hist.due true ka C) z T w Y -> kept d0 r0 (S C) m Y w B ->
 exists dst,c -[tm]->+ dst /\ lin3x03_root.refusedAt n (S C) m B FbN dst.
Proof.
 intros RR FD Fr Act Kp. pose proof (proj2 (proj2 RR)) as Late.
 rewrite (@lin3h15_e525_plan.amount_at true) in Act.
 destruct (lin3e673_free.walk_budgetO true n FbN T C z c Y w FD
   (lin3x03_budget.budget_beforeU n C ltac:(clear - K;lia) ltac:(clear - FD;lia) ltac:(clear - Late;lia)) Fr Act) as (c1 & R1 & F1).
 destruct (lin3x08_root.to_refusal n (S C) ltac:(clear - K;lia) m FbN Y w c1 B RR F1 Kp) as (dst & Run & E).
 exists dst. exact (conj (progress_evstep_trans _ _ _ _ R1 Run) E).
Qed.
End G.
Lemma half_even C : C mod 2=0 -> markerAt 2 C=C/2 /\ S C/2=C/2.
Proof.
 intro E. unfold lin3e259_index.markerAt. rewrite Nat.add_1_r.
 assert (S C/2=C/2);[|split;assumption].
 pose proof (Nat.div_mod C 2 ltac:(discriminate)) as D. rewrite E in D.
 symmetry. apply (Nat.div_unique (S C) 2 (C/2) 1);[lia|]. lia.
Qed.
End lin3x10_root.

Module lin3x10_mergeroot.
Import Znumtheory Zpow_facts lin3r_rules lin3d25_window lin3e9_unit lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e34_tr lin3h15_base.
Local Open Scope nat_scope.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due LINE_ (level n) 0).
Lemma toll_three P : lin3e38_sz.RegSz P -> (lin3e227_upper.tollL P<=3*AP P)%Z.
Proof.
 intro R. pose proof (lin3e38_sz.AP_R P R) as A. pose proof (lin3e38_sz.UK_R P R) as B.
 pose proof (lin3e38_sz.L_A P R) as L. pose proof (lin3e38_sz.n_A P R) as N0. pose proof (lin3e38_sz.A_big P R) as Bg.
 change (lin3e227_upper.tollL P) with (lin3d25_window.UoN P+lin3s6_kd.KdC P)%Z. lia.
Qed.
Definition leanAtRoot (n C:nat) : Prop :=
 let x:=lin3e573_order.valueAt (low n) (seed n) C (markerAt 2 C) in
 (AP (upperP (level n))<x<lin3e227_upper.tollL (upperP (level n)))%Z.
Lemma early_bounds n C : 7<=level n -> lin3h68_root.firstOverL LINE_ (level n) C -> C mod 2=1 -> leanAtRoot n C ->
 forall i,i<markerAt 2 C -> (dlo (low n)<=lin3e573_order.valueAt (low n) (seed n) C i<=AP (dP (low n)))%Z.
Proof.
 intros K F Odd Pr i I. set (k:=level n) in *.
 destruct (lin3h70_root.bottom_readyL LINE_ k (ltac:(clear - K;lia))) as [V Rap].
 pose proof (lin3h70_root.bottom_ageL LINE_ k C ltac:(lia) F) as Age. unfold lin3h15_base.first_date in Age. change (@lin3h15_base.irr LINE_) with LINE_ in Age.
 pose proof V as (D & Reg & Cap & Low).
 assert (MC:markerAt 2 C=S (C/2) /\ C/2<C /\ C/2<=C-1 /\ C=S (C-1)).
 { unfold lin3e259_index.markerAt. pose proof (Nat.div_mod C 2 ltac:(discriminate)) as E. rewrite Odd in E.
   assert ((C+1)/2=S (C/2)) by (symmetry;apply (Nat.div_unique _ 2 _ 0);lia). lia. }
 destruct MC as (E1 & E2 & E3 & E4).
 split;[exact (lin3e669_align.floor_value _ _ C i V ltac:(lia))|].
 refine (Z.le_trans _ _ _ (lin3e573_order.mark_order _ _ C i C (C/2) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) _).
 unfold leanAtRoot in Pr. fold k in Pr. rewrite E1 in Pr. cbv zeta in Pr.
 rewrite (lin3e717_cap.mark_across _ _ C (C/2) D E2) in Pr.
 pose proof (lin3e665_align.aged_mark (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due LINE_ k 0) (C-1) (C/2) D E3) as Ag. rewrite <-E4 in Ag.
 pose proof (lin3e669_align.floor_value _ _ (C-1) (C/2) V E3) as Fl.
 pose proof (proj1 (proj2 (proj2 (proj2 D)))) as LO.
 destruct Rap as (Lam & Kap & _). pose proof (toll_three _ Reg) as T3. change (dP (lin3e257_measured.lowD k 3)) with (upperP k) in T3 |- *.
 revert Ag Pr. generalize (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due LINE_ k 0) C (C/2)). revert Fl.
 generalize (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due LINE_ k 0) (C-1) (C/2)). intros w Fl v Ag Pr.
 assert (W0:(0<=w)%Z) by (exact (Z.le_trans _ _ _ LO Fl)).
 assert (X:(16*w<=v)%Z) by (clear - Ag Lam Kap W0;nia). clear - X Pr T3 W0. lia.
Qed.
Lemma early_paid n C : 7<=level n -> lin3h68_root.firstOverL LINE_ (level n) C -> C mod 2=1 -> leanAtRoot n C ->
 lin3e594_pass.paidSteps (low n) (seed n) C (markerAt 2 C) /\ lin3e664_solid.intact (low n) (seed n) (S C) (markerAt 2 C).
Proof.
 intros K F Odd Pr. pose proof (early_bounds n C K F Odd Pr) as B. set (k:=level n) in *.
 destruct (lin3h70_root.bottom_readyL LINE_ k (ltac:(clear - K;lia))) as [V _].
 pose proof (proj1 (proj2 (proj2 (proj2 (proj1 V))))) as LO.
 destruct (lin3e323_land.bottom_ledger k 3 ltac:(clear - K;lia)) as (_ & _ & _ & _ & Gap).
 split.
 - intros i I. split;[exact (Z.le_trans _ _ _ LO (proj1 (B i I)))|].
   exact (lin3x08_tick.bottom_landL LINE_ k C C i K F (le_n _) (Nat.lt_le_incl _ _ I) (B i I)).
 - unfold lin3e664_solid.intact,lin3e544_head.solid,lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by (clear;lia).
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. exact (Gap _ (B i ltac:(clear - I;lia))).
Qed.
Lemma half_odd C : C mod 2=1 -> S C/2=markerAt 2 C.
Proof. intro E. unfold lin3e259_index.markerAt. rewrite Nat.add_1_r. reflexivity. Qed.
End Mass.
End lin3x10_mergeroot.

Module lin3xe3_root.
(* If the first date at which rootLimit fails is odd, the root price has the prescribed residue. *)
Import Individual62 lin3r_rules lin3e34_tr lin3e223_place lin3e41_tow lin3e573_order lin3e259_index lin3e257_measured lin3e669_origin.
Local Opaque valueAt upperP.
Local Notation low k := (lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Lemma big_up k : 6<=k -> 976<=upperP k.
Proof. intro K. exact (proj1 (proj1 (lin3e42_fast.regA_PL k 1 ltac:(lia)))). Qed.
Section Contact.
Variables (k C:nat).
Hypothesis K : 6<=k.
Hypothesis F : lin3e548_cut.firstOver k C.
Hypothesis Odd : C mod 2=1.
Local Notation d := (low k).
Local Notation r := (seed k).
Local Notation m := (markerAt 2 C).
Local Notation x := (valueAt d r C m).
Lemma half_facts : m=S (C/2) /\ C/2<C /\ C/2<=C-1 /\ C=S (C-1) /\ m<=C /\ 2*m=S C.
Proof using K Odd.
 unfold markerAt. pose proof (Nat.div_mod C 2 ltac:(discriminate)) as E. rewrite Odd in E.
 assert ((C+1)/2=S (C/2)) by (symmetry;apply (Nat.div_unique _ 2 _ 0);lia). lia.
Qed.
Lemma root_residue : (x mod lin3e9_inv.mZ (dh d)=dc d)%Z.
Proof.
 pose proof (bottom_age k C (lin3r_rules.le_4_6 _ K) F) as Age. destruct half_facts as (E1 & E2 & E3 & E4 & E5 & E6).
 rewrite bottom_price by lia. exact (proj2 (lin3e504_class.marker_class k (S C) m ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
End Contact.
End lin3xe3_root.

Module lin3exk_root.
(* A fee that holds one frozen word (hold_enough): both fees a root can carry are of this kind. *)
Import Individual62 lin3r_rules lin3e9_inv lin3e227_upper lin3e774_residue lin3e38_sz lin3e35_hcr lin3e35_kap.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma hold_enough P G a : RegSz P -> lin3e288_reserve.rich P G -> 0<=a -> lin3e776_enough.enoughSlot P (lin3e288_reserve.hold P G a).
Proof.
 intros R Rich A. unfold lin3e288_reserve.rich in Rich. rewrite lin3e93_sweep.p4_eq in Rich.
 pose proof (pow4_L P) as E. rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia. pose proof (proj1 R) as Big.
 pose proof (LpN_lin P) as LB.
 unfold lin3e776_enough.enoughSlot,lin3e288_reserve.hold,tollL,gz.
 rewrite (KR_R P R),(UoN_R P R),(KdC_R P R). unfold scale.
 set (X:=4^Z.of_nat P) in *.
 assert (J:700*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 replace (256*X*X) with (256*(X*X)) by ring.
 assert (T:forall u v:Z,u<=v -> u<=Z.of_N (Z.to_N v)) by (clear;intros;lia). apply T. lia.
Qed.
End lin3exk_root.

Module lin3v13_root.
(* The root is chosen from its initial date and markers alone.
   The last return can be attached once it is known. *)
Import lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law lin3e716_iter lin3e725_tag lin3f18_sweep.
Local Opaque rootDate.
Definition ready k u m :=
 let d:=lowD k 3 in let r:=due k 0 in
 pricesFit d r u m /\ forall t,canKeep d r (u+t) (savedCount d r u m t).

Lemma seed_ready k u m : 6<=k -> seedCase k u m -> ready k u m.
Proof.
 intros K Case. exact (conj (seed_tags k u m K Case) (proj2 (seed_keep k u m (lin3r_rules.le_4_6 _ K) Case))).
Qed.

Lemma next_ready k : let C:=rootDate k in
 6<=k -> pricesFit (lowD k 3) (due k 0) (S C) (markerAt 2 C) ->
 ready k (S C) (markerAt 2 C).
Proof.
 intros C K T. split;[exact T|].
 exact (lin3x05_site.next_any k C (lin3r_rules.le_4_6 _ K) (root_date k (lin3r_rules.le_4_6 _ K))).
Qed.
End lin3v13_root.

Module lin3x07_lend.
Import Znumtheory Zpow_facts lin3r_rules.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Section LineEnd.
Variable (rootRow:lin3e257_budget.fields).
Definition frontV : lin3i42_link.gfront := lin3i42_link.botG (FE,3) rootRow.
End LineEnd.
End lin3x07_lend.

Module lin3x08_plug.
Import Znumtheory Zpow_facts lin3e221_loop lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation rootReady := lin3x08_ready.rootReady.
Local Notation cutDate := lin3x03_mid.cutDate.
Local Notation cutRow := lin3x03_mid.cutRow.
Theorem root_ready n m t0 : t0<=3 -> 5<=level n -> (forall Q,Q<cutDate m t0 -> @lin3h17_e546_gate.rootLimit true (level n) Q) ->
 (forall Q,Q<cutDate m t0 -> lin3h05_origin.roomAtO true n Q) ->
 rootReady n (cutDate m t0) -> lin3w09_root.rootPart n m (cutDate m t0) (cutRow n m t0).
Proof.
 intros T0 K Lim Room RR FbN X c (T1 & post1 & Fr & Y & W2).
 destruct (lin3x03_root.root_quietC n m t0 T0 K Lim Room FbN T1 post1 c Y Fr) as (c3 & Run3 & (Far & O & _ & So)).
 assert (I0:lin3e664_solid.intact (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) (cutDate m t0) (lin3e259_index.markerAt 2 (cutDate m t0))).
 { unfold lin3e664_solid.intact. rewrite lin3h90_root.bottom_writesL;[exact So|clear - K;lia|unfold lin3x03_mid.cutDate;clear;lia]. }
 destruct (lin3x08_root.ready_refusal n (cutDate m t0) (cutRow n m t0) K RR FbN T1 post1 c3 X ltac:(unfold lin3x03_mid.cutDate;clear;lia)
   O I0 Far W2) as (dst & Run4 & At).
 exists dst. split;[exact (evstep_trans _ _ _ _ Run3 Run4)|exact At].
Qed.
Lemma date_one m : 2*(2*m+4+2)+1=4*m+13. Proof. clear. lia. Qed.
Lemma odd_one m : (4*m+13) mod 2=1.
Proof. replace (4*m+13) with (1+(2*m+6)*2) by (clear;lia). rewrite Nat.Div0.mod_add. reflexivity. Qed.
End lin3x08_plug.

Module lin3xb1_mid.
Import lin3e41_tow lin3e276_trail lin3e35_cst lin3e230_cost lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e20_asc lin3e20_zone
 lin3e34_tr lin3e276_enter lin3e525_tick lin3e257_gate lin3e672_lean lin3e230_enter lin3v12_mid.
Local Open Scope Z_scope.
Definition midRowC d r rs G g gf := midScan d r rs /\
 readyGap d (rs,G,Some g,Some gf) /\
 lin3e526_child.childReady (2*S (dP d)+2) (lin3e229_hit.hitValue (dP d) (outR d r (length rs)) (Z.of_N g)) /\ 0<=thirdGap (dP d) gf.
Theorem mid_childC d r rs G g gf s n Y :
 let row:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=outR d r (length rs) in
 midRowC d r rs G g gf ->
 (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 exists Bs u m, left_labels P rs r s n Bs /\ ge2 Bs /\
 measured_child P x g u m /\
 forall l Rt, upAt P l s n Y (denZ P [lvOf P row] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros row P x (Scan & (HG & Hg) & W & U) S0 R. pose proof Scan as (D & _ & _ & _ & _ & _ & E).
 change (G=(6*lin3e0_fastphi.LpF P)%N) in HG. subst G.
 destruct (mid_labels d r rs s n Y Scan S0 R) as (Bs & a & b & h & rho & m & X & M & Z0 & O & Q).
 change (last (newL P r rs) 0=x) in E. fold P in M,O,Q. rewrite E in O,Q.
 exact (lin3e526_child.child_from P x g gf _ (left_labels P rs r) s n Y Bs a b h rho m (proj1 D) W Hg U X M Z0 O Q).
Qed.
Local Open Scope nat_scope.
Local Opaque thirdGap further.
Theorem mid_walkC d r rs G g gf z R w T :
 let P:=dP d in let x:=lastPaid P r rs in
 midRowC d r rs G g gf ->
 walks (Pnx P) (further P x g gf) z R w T ->
 walks P r (lvOf P (rs,G,Some g,Some gf)::z) R
 (lvOf P (afterCarry P r rs g)::w) T.
Proof.
 intros P x H Child. pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 H))))))) as L. change (x=outR d r (length rs)) in L.
 rewrite L in Child. unfold afterCarry,lvOf. fold x. rewrite L.
 exact (lin3e673_carry.parent_from P r _ rs g gf _ z R w T (proj2 (proj2 (proj2 H))) (fun s n Y S0 E=>mid_childC d r rs G g gf s n Y H S0 E) Child).
Qed.
End lin3xb1_mid.

Module lin3xv5_slot.
(* The slots after a root at C = 1 mod 4 for a contact up to 6 * 4^P. *)
Import Individual62 lin3e223_place lin3e257_measured lin3e669_origin lin3e715_saved lin3e27_geo lin3e720_land lin3e722_price lin3e724_origin lin3e668_law
 lin3e257_gate lin3e505_pay lin3e548_cut lin3e504_hist lin3e38_lvl lin3e259_index lin3i09_slots lin3e551_gap lin3e38_k2 lin3e42_fast lin3x05_slot
 lin3x05_carry lin3x05_slotg lin3x93_wide lin3xv5_poly.
Lemma root_wideV k C :
 let x:=exitPay k C (markerAt 2 C) in 6<=k -> 3<=C -> (x<=6*4^Z.of_nat (upperP k))%Z -> widePriceV (upperP k) x.
Proof.
 intros x K L X.
 assert (J:markerAt 2 C<C).
 { unfold markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). lia. }
 split;[exact (pay_floor k C (markerAt 2 C) (lin3r_rules.le_4_6 _ K) ltac:(lia) ltac:(lia))|]. split;[exact X|].
 unfold x. rewrite <-(mark_out k _ _ ltac:(lia)),<-(bottom_price k _ _ ltac:(lia)). exact (lin3e715_saved.marker_digit k C _ (lin3r_rules.le_4_6 _ K) J).
Qed.
Theorem slot_oneV k C :
 let x:=exitPay k C (markerAt 2 C) in
 6<=k -> firstOver k C -> 12<=C -> C mod 4=1 -> (x<=6*4^Z.of_nat (upperP k))%Z ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k (S C)) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.F1,3).
Proof.
 intros x K F L M X. pose proof (root_wideV k C K ltac:(lia) X) as Wx. fold x in Wx.
 pose proof (launch_one C L M) as E.
 pose proof (slots_two k (S C) ltac:(lia) (mod_next C 1 M ltac:(lia))) as S2.
 rewrite (final_same C L ltac:(lia)) in S2. cbv zeta in S2.
 set (u:=S (finalCall C)) in *. set (v:=launch u) in *.
 assert (U:4*u+7<C) by (rewrite E;unfold v,launch;lia).
 assert (J:S (markerAt 2 v)=markerAt 2 C).
 { rewrite E. unfold markerAt,v,launch.
   pose proof (Nat.div_mod (4*S (S u)+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (4*S (S u)+1) 2 ltac:(lia)).
   pose proof (Nat.div_mod (S (4*S (S u))+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (4*S (S u))+1) 2 ltac:(lia)). lia. }
 assert (Xe:outR (lowD k 3) (scaleR (lowD k 3) (lin3e504_hist.due k v)) (S (markerAt 2 v))=x).
 { change (scaleR (lowD k 3) (lin3e504_hist.due k v)) with (lam2*lin3e504_hist.due k v+lin3e38_k2.kap2K k)%Z.
   rewrite <-(due_step k v ltac:(lia)). rewrite J. unfold x,lin3h15_e505_pay.exitPay. rewrite E at 2. reflexivity. }
 rewrite Xe in S2. rewrite S2. split;[|reflexivity]. unfold lin3i42_link.botOKG.
 pose proof (earlier k C v (lin3r_rules.le_4_6 _ K) F ltac:(unfold v,launch;lia) ltac:(lia)) as A0.
 pose proof (return_price k C u (lin3r_rules.le_4_6 _ K) F U) as Rt. pose proof (regA_PL k 1 ltac:(lia)) as R. change (PL k 1) with (upperP k) in R.
 pose proof (wide_savedV (upperP k) _ x _ R (quarter k) A0 Wx (rich_richW _ _ Rt)) as S0. cbv zeta in S0.
 split;[reflexivity|]. split;[exact (quarter k)|]. split;[exact (wide_middleV _ _ R (quarter k) Wx)|].
 split;[exact (proj1 S0)|]. split;[exact (proj1 (proj2 R))|exact (proj2 S0)].
Qed.
End lin3xv5_slot.

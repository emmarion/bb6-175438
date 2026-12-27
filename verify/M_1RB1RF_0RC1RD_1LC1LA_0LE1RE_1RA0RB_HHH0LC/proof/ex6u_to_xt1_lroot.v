(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 c3_to_d28_climb e105_to_e707_train e110_to_h08_path e16_to_e16_chk e17_to_f74_low e184_to_e227_upper
 e185_to_e650_third e202_to_i05_turn e20_to_ex5_tie e221_to_e613_wide e227_to_e335_child e229_to_e549_four e232_to_e493_land e239_to_e506_start
 e246_to_h10_exit e246_to_i25_sizes e259_to_i38_budget e267_to_e581_range e272_to_e317_one e272_to_h69_last e27_to_e28_merge e27_to_e38_up
 e27_to_xv8_fall e289_to_f80_f31_ten e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e343_to_e695_law e38_to_e579_speed e395_to_e761_measure
 e39_to_w08_pow e409_to_h50_bridge e445_to_i49_final e448_to_f23_slots e491_to_e706_join e499_to_e512_hit e570_to_e617_path e610_to_h07_all
 e630_to_e674_lift e644_to_e648_wide e645_to_x17_dig e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear
 e679_to_e695_base e697_to_h22_four e713_to_e722_cap e714_to_x04_gap e725_space_to_space e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot
 e766_to_xt2_walk e774_to_xf2_cut ex6_to_h24_blank ex6u_to_i31_tower ex6u_to_xb1_scan ex6u_to_xt1_lscan f17_to_h93_rows h09_to_h50_depth
 h18_to_h32_touch h20_to_h30_restart h32_to_x21_row h68_to_x12_v_i40_rows h92_to_x75_band i03_to_zf0_contact i04_to_w08_occ i32_to_i35_ten
 i42_to_xy3_slot v15_to_x01_empty v20_to_xm9_room.
From L3 Require lin3h85_turn lin3x08_root.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation lv := lin3e34_tr.lvOf.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.

Module lin3w09_root.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e221_loop lin3e223_place lin3h05_origin lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr
 lin3e41_fin lin3e525_tick lin3h17_e512_turn lin3h17_e546_gate lin3h18_touch lin3h18_cycle lin3h22_values lin3v20_mid.
Local Open Scope nat_scope.
Local Notation runsZ := lin3e20_zone.runsZ.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Section Call.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation DL := (2*m+4).
Local Notation paidRoot D := (lv up (lin3e525_tick.afterCarry up (@due true (level n) (2*D+3))
  (@lin3h15_e504_class.writes true (level n) (2*D+3) (S (S D))) (@lin3h16_e507_seq.fee true (level n) D))).
Definition callEnd (FbN:N) (ws:list lin3f27_fold.rowD) (X:list run) (c:Q*tape) : Prop :=
 exists (T:list run) (post:list lev),
  freeAtT n FbN T (S (2*DL+3)) (paidRoot DL::post) c /\ @rowReady true ka DL (rfd (DL-2)) /\ runsZ (Pnx up) post T=rowsRuns ws X.
Definition rootPart (CR:nat) (v0:lin3e257_budget.fields) : Prop :=
 forall (FbN:N) ws X (c:Q*tape), callEnd FbN ws X c -> exists dst,c -[tm]->* dst /\ lin3x03_root.atRefusalV n CR v0 FbN ws X dst.

End Call.
End lin3w09_root.

Module lin3ex6u_y01h_orbit.
Import Znumtheory Zpow_facts lin3e27_geo lin3e9_inv lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3e41_tow lin3e20_zone lin3e34_tr
 lin3e41_fin lin3e288_reserve lin3e525_tick lin3h17_e546_gate lin3h22_values lin3h36_four lin3h51_adm lin3h40_route.
Local Open Scope nat_scope.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation ldat := lin3e41_tow.ldat.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Definition rowTies (M c:nat) (Hf qf:nat->nat) : Prop :=
 (forall j,c<=j<M -> Hf j=dt Hf qf (S j)) /\ Hf M=10 /\ 13*4^(M-c)-3<Hf c.
Section Lists.
Variables (n:nat) (d2:ldat) (dsc:nat->ldat) (qf:nat->nat).
Local Notation bT := (lin3i27_grow.baseT n d2 dsc).
Fixpoint cutL (i a b:nat) : rowsT := match a with O => [] | S a' => (dsc i,bT i,13*4^(a'+b)-3)::cutL (S i) a' b end.
Fixpoint rowsC (i a:nat) : list (ldat*Z) := match a with O => [] | S a' => (dsc i,bT i)::rowsC (S i) a' end.
Fixpoint qsL (i a:nat) : list nat := match a with O => [] | S a' => qf i::qsL (S i) a' end.
Lemma cut_split a : forall i b, lin3i37_inst.rowsTen n d2 dsc i (a+b)=cutL i a b++lin3i37_inst.rowsTen n d2 dsc (i+a) b.
Proof.
 induction a as [|a IH];intros i b.
 - rewrite Nat.add_0_r. reflexivity.
 - cbn [Nat.add lin3i37_inst.rowsTen cutL app]. rewrite (IH (S i) b). replace (S i+a) with (i+S a) by (clear;lia). reflexivity.
Qed.
Lemma cut_len a : forall i b, length (cutL i a b)=a.
Proof. induction a as [|a IH];intros i b;[reflexivity|]. cbn [cutL length]. rewrite IH. reflexivity. Qed.
Lemma ten_len a : forall i, length (lin3i37_inst.rowsTen n d2 dsc i a)=a.
Proof. induction a as [|a IH];intros i;[reflexivity|]. cbn [lin3i37_inst.rowsTen length]. rewrite IH. reflexivity. Qed.
Lemma cut_rows a : forall i b, lin3i36_line.rowsOf (cutL i a b)=rowsC i a.
Proof. induction a as [|a IH];intros i b;[reflexivity|]. cbn [cutL lin3i36_line.rowsOf rowsC]. rewrite IH. reflexivity. Qed.
Lemma cut_bot a i b : lin3i36_line.botDate (cutL i a b) (13*4^b-3)=13*4^(a+b)-3.
Proof. destruct a as [|a];[reflexivity|]. cbn [cutL lin3i36_line.botDate]. exact (lin3i37_inst.third_ten (a+b)). Qed.
Lemma cut_aligned a : forall i b, lin3i36_line.aligned (cutL i a b) (13*4^b-3).
Proof. induction a as [|a IH];intros i b;[exact I|]. cbn [cutL lin3i36_line.aligned]. split;[exact (eq_sym (cut_bot a (S i) b))|exact (IH (S i) b)]. Qed.
End Lists.
End lin3ex6u_y01h_orbit.

Module lin3x10_leanroot.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e9_unit lin3b1_jump lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin
 lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e288_reserve lin3e42_fast lin3e525_tick lin3h16_e511_scale lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation markerAt := lin3e259_index.markerAt.
Local Opaque lin3e227_relay.balanceAt.
Definition rootPartG (n m C:nat) (B:list lin3f27_fold.rowD -> list run -> list run) : Prop :=
 forall (FbN:N) ws X (c:Q*tape),lin3w09_root.callEnd n m FbN ws X c ->
 exists dst,c -[tm]->* dst /\ lin3x10_root.atRefusalG n C (B ws X) FbN dst.
Definition leanRootAt (n m:nat) : Prop :=
 (forall Q,Q<4*m+12 -> @lin3h17_e546_gate.rootLimit true (level n) Q) /\ ~ @lin3h17_e546_gate.rootLimit true (level n) (4*m+12) /\
 lin3x10_root.leanAtRoot n (4*m+12) /\ 4*m+13<lastTurnL (level n).
Definition leanB (n m:nat) (ws:list lin3f27_fold.rowD) (X:list run) : list run :=
 lin3e766_turn.spareRear (lin3e257_measured.lowD (level n) 3)
  (lin3e573_order.valueAt (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) (4*m+12) (markerAt 2 (4*m+12)))
  (@lin3h17_e512_turn.refund true (level n) (2*m+4)) (rowsRuns ws X).
Lemma p4_pow q : lin3e93_sweep.p4 q=(4^Z.of_nat q)%Z.
Proof. unfold lin3e93_sweep.p4. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mul_1_l,Z.pow_mul_r by lia. reflexivity. Qed.
Lemma rich_slot P G : lin3e42_fast.RegA P -> lin3e288_reserve.rich P G ->
 (4096<=G)%N /\ (KR P+lin3e227_upper.tollL P+4<=Z.of_N G)%Z.
Proof.
 intros R H. pose proof (proj1 (proj1 R)) as P0.
 assert (P1:1<=P) by (clear - P0;lia).
 pose proof (lin3e38_sz.KR_R P (proj1 R)) as A. pose proof (lin3e108_end.KR_UKg P P1) as B.
 assert (U:lin3e108_end.UKg P=lin3e227_upper.tollL P) by exact (lin3e108_end.UKg_C P).
 pose proof (lin3e38_sz.L_A P (proj1 R)) as L. pose proof (lin3e38_sz.A_big P (proj1 R)) as Bg.
 unfold lin3e288_reserve.rich in H. rewrite p4_pow in H.
 revert A B U L Bg H. generalize (4^Z.of_nat P)%Z, (Z.of_N (LpN P)), (KR P), (lin3e108_end.UKg P), (lin3e227_upper.tollL P).
 intros a l k u t A B U L Bg H. assert (Z:(1000000*a<=a*a)%Z) by (clear - Bg;nia). split;lia.
Qed.
Theorem root_lean n m : 7<=level n -> level n<=16*m+43 -> leanRootAt n m ->
 (forall Q,Q<4*m+12 -> lin3h05_origin.roomAtO true n Q) ->
 rootPartG n m (4*m+12) (leanB n m).
Proof.
 intros K HD (Lim & Over & Pr & Late) Room FbN ws X c (T1 & post1 & Fr & Y & W2).
 assert (Ec:4*m+12=2*(2*m+4+2)+0) by (clear;lia).
 assert (Lim2:forall Q,Q<2*(2*m+4+2)+0 -> @lin3h17_e546_gate.rootLimit true (level n) Q) by (rewrite <-Ec;exact Lim).
 assert (Room2:forall Q,Q<2*(2*m+4+2)+0 -> lin3h05_origin.roomAtO true n Q) by (rewrite <-Ec;exact Room).
 destruct (lin3x03_root.root_quietC n m 0 ltac:(clear;lia) HD K Lim2 Room2 FbN T1 post1 c Y Fr) as (c3 & Run3 & (Far & O & _ & So)).
 rewrite <-Ec in Far,O,So. cbn [lin3x03_quiet.quietRow] in Far,O.
 assert (Em:markerAt 2 (4*m+12)=2*m+4+2).
 { unfold lin3e259_index.markerAt. symmetry. apply (Nat.div_unique _ 2 _ 1);clear;lia. }
 assert (Ri:lin3e288_reserve.rich (upperP (level n)) (@lin3h17_e512_turn.refund true (level n) (2*m+4))).
 { apply (@lin3h18_call.refund_rich true (level n) (2*m+4) K).
   apply Lim. clear. lia. }
 destruct (rich_slot _ _ (lin3e42_fast.regA_PL (level n) 1 ltac:(clear - K;lia)) Ri) as [Min Rm].
 assert (F:lin3h68_root.firstOverL true (level n) (4*m+12)) by (split;[exact Lim|exact Over]).
 assert (E2:(4*m+12) mod 2=0) by (replace (4*m+12) with ((2*m+6)*2) by (clear;lia);apply Nat.Div0.mod_mul).
 destruct (lin3x10_root.lean_refusal n (4*m+12) (@lin3h17_e512_turn.refund true (level n) (2*m+4)) FbN T1 post1 c3 K E2 F Pr
   ltac:(replace (S (4*m+12)) with (4*m+13) by (clear;lia);exact Late) (lin3x03_site.date_early n (4*m+12) K Lim Over) ltac:(clear;lia)) as (dst & Run4 & At).
 - unfold lin3e664_solid.intact. rewrite lin3h90_root.bottom_writesL;[exact So|clear - K;lia|clear;lia].
 - exact Min.
 - exact Rm.
 - rewrite Em. exact Far.
 - exists dst. split;[exact (evstep_trans _ _ _ _ Run3 (progress_evstep _ _ _ Run4))|]. rewrite W2 in At. exact At.
Qed.
Lemma lean_ready n m : 7<=level n -> leanRootAt n m -> lin3x10_root.overReady n (4*m+12).
Proof.
 intros K (Lim & Over & _ & Late). apply (lin3x10_root.ready_any n (4*m+12) K);[split;[exact Lim|exact Over]|].
 replace (S (4*m+12)) with (4*m+13) by (clear;lia). exact Late.
Qed.
Lemma lean_shape n m ws X : lin3x10_root.leanAtRoot n (4*m+12) ->
 let d:=lin3e257_measured.lowD (level n) 3 in
 let x:=lin3e573_order.valueAt d (@lin3h15_e504_hist.due true (level n) 0) (4*m+12) (markerAt 2 (4*m+12)) in
 leanB n m ws X=trailRuns [lin3e525_tick.sixGap (dP d)] (lin3e766_lean.slotChild (dP d) x
  (@lin3h17_e512_turn.refund true (level n) (2*m+4)) (lin3e716_rear.fall d x) (rowsRuns ws X)).
Proof.
 intros Pr d x. unfold leanB,lin3e766_turn.spareRear. fold d. fold x.
 replace (x<=?AP (dP d))%Z with false;[reflexivity|]. symmetry. apply Z.leb_gt. exact (proj1 Pr).
Qed.
End lin3x10_leanroot.

Module lin3x31_empty.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3e512_turn lin3h15_e504_hist
 lin3h15_e525_plan lin3e20_zone lin3e34_tr lin3e525_tick lin3h15_base lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation kept := lin3e716_rear.kept.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Opaque lin3e227_relay.balanceAt.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation cutDate := lin3x03_mid.cutDate.
Local Notation cutRow := lin3x03_mid.cutRow.
Definition emptySlot (n C:nat) (v:lin3e257_budget.fields) : lin3e257_budget.fields :=
 let '(mm,G,_,b):=v in (mm,lin3e525_tick.sixGap (upperP (level n)),Some (lin3e716_empty.extraPay (low n) (seed n) C (markerAt 2 C) G),b).
Definition emptyRow (n m t0:nat) : lin3e257_budget.fields := emptySlot n (cutDate m t0) (cutRow n m t0).
Definition emptyRootAt (n m t0:nat) : Prop :=
 (forall Q,Q<cutDate m t0 -> @lin3h17_e546_gate.rootLimit true (level n) Q) /\ ~ @lin3h17_e546_gate.rootLimit true (level n) (cutDate m t0) /\
 lin3h68_root.rootEmptyL true (level n) (cutDate m t0) /\ S (cutDate m t0)<lastTurnL (level n).
Lemma mark_next C : C mod 2=0 -> markerAt 2 (S C)=S (C/2).
Proof.
 intro E. pose proof (Nat.div_mod C 2 ltac:(discriminate)) as D. rewrite E in D.
 unfold lin3e259_index.markerAt. symmetry. apply (Nat.div_unique (S C+1) 2 (S (C/2)) 0);lia.
Qed.
Local Transparent lin3e675_zero.fitsRow.
Theorem ready_empty n C : 7<=level n -> lin3h68_root.firstOverL true (level n) C -> C mod 2=0 -> S C<lastTurnL (level n) -> lin3x08_ready.rootReady n (S C).
Proof.
 intros K F Ev Late. destruct (lin3x10_root.ready_any n C K F Late) as (FD & Keep & _).
 split;[exact FD|]. split;[|exact Late].
 rewrite (mark_next C Ev). destruct (lin3x10_root.half_even C Ev) as [_ E2].
 pose proof (Keep 0) as Kp. cbn [lin3e716_iter.savedCount] in Kp. rewrite Nat.add_0_r in Kp. destruct Kp as (_ & Fit & Force & _).
 rewrite E2 in Fit. set (k:=level n) in *.
 destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap].
 pose proof (lin3h70_root.bottom_ageL true k C K F) as Age. pose proof Age as Age0. unfold lin3h15_base.first_date in Age0. change (@lin3h15_base.irr true) with true in Age0.
 pose proof (Nat.Div0.mul_div_le C 2) as X.
 refine (lin3e716_iter.keep_later (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) (S C) (S (C/2)) 0 V eq_refl Rap _ _ _ Force _).
 - intros v i L J B. refine (lin3x08_tick.bottom_landL true k C v i K F ltac:(clear - L;lia) _ B).
   unfold lin3e259_index.markerAt. exact (Nat.le_trans _ _ _ J (Nat.Div0.div_le_mono (S C) (v+1) 2 ltac:(clear - L;lia))).
 - clear - X Age0. lia.
 - unfold lin3e675_zero.fitsRow in Fit |- *. cbv zeta in Fit |- *. left. destruct Fit as [Y|[Y _]];clear - Y;lia.
 - intros Q j L J. pose proof (Nat.Div0.mul_div_le (S C) 2) as X2.
   rewrite lin3h70_root.bottom_priceL by (clear - K;lia).
   exact (proj2 (@lin3h15_e504_class.marker_class true k (S Q) j ltac:(clear - K;lia) ltac:(clear - X2 J L;lia)) ltac:(clear - X2 J L Age;lia)).
Qed.
Theorem empty_contact n C G b (T:list run) :
 7<=level n -> C mod 2=0 -> 0<C -> lin3h68_root.firstOverL true (level n) C -> lin3h68_root.rootEmptyL true (level n) C ->
 lin3e664_solid.intact (low n) (seed n) C (markerAt 2 C) ->
 @lin3h15_e505_step.fundsAt true (level n) C (markerAt 2 C,G,None,b) ->
 exists w,lin3e672_lean.walks (upperP (level n)) (@lin3h15_e504_hist.due true (level n) C)
   (@lin3h15_e505_step.line true (level n) C (markerAt 2 C,G,None,b) []) T w T /\
  kept (low n) (seed n) (S C) (markerAt 2 (S C)) T w (slotRuns (upperP (level n)) (emptySlot n C (markerAt 2 C,G,None,b)) T).
Proof.
 intros K Ev C0 F [_ X] Old Fu. rewrite (mark_next C Ev). destruct (lin3x10_root.half_even C Ev) as [E1 _].
 destruct (lin3h70_root.bottom_readyL true (level n) (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap].
 assert (J:markerAt 2 C<=C) by (rewrite E1;pose proof (Nat.Div0.mul_div_le C 2) as Y;clear - Y;lia).
 destruct (lin3e670_full.full_price (low n) (seed n) C (markerAt 2 C) V J X
   (fun i L=>lin3x08_tick.bottom_landL true (level n) C C i K F (le_n _) L)) as [Pay Next].
 assert (W:lin3e594_prefix.saved (low n) (seed n) C (markerAt 2 C)=@lin3h15_e504_class.writes true (level n) C (markerAt 2 C)).
 { apply lin3h90_root.bottom_writesL;[clear - K;lia|exact C0]. }
 destruct (lin3e716_empty.extra_kept (low n) (seed n) C (markerAt 2 C) G b T (proj1 V) Old J Pay
   ltac:(apply lin3e558_quiet.give_stock;rewrite W;exact Fu) Next) as (w & Act & Kp).
 exists w. split.
 - rewrite <-(lin3h70_root.bottom_cashL true (level n) C) by (clear - K;lia).
   unfold lin3h15_e505_step.line,lin3h15_e505_step.frame. rewrite <-W.
   exact (lin3x08_tick.goes_walk _ _ _ _ _ Act).
 - rewrite E1 in Kp at 1. exact Kp.
Qed.
Theorem empty_refusal n C G b (FbN:N) ws X (T:list run) (post:list lev) (c:Q*tape) :
 7<=level n -> C mod 2=0 -> lin3h05_origin.first_dateO true (level n)<=C -> 0<C ->
 lin3h68_root.firstOverL true (level n) C -> lin3h68_root.rootEmptyL true (level n) C -> S C<lastTurnL (level n) ->
 lin3e664_solid.intact (low n) (seed n) C (markerAt 2 C) ->
 @lin3h15_e505_step.fundsAt true (level n) C (markerAt 2 C,G,None,b) ->
 freeAtT n FbN T C (@lin3h15_e505_step.line true (level n) C (markerAt 2 C,G,None,b) post) c ->
 runsZ (Pnx (upperP (level n))) post T=rowsRuns ws X ->
 exists dst,c -[tm]->+ dst /\ lin3x03_root.atRefusalV n (S C) (emptySlot n C (markerAt 2 C,G,None,b)) FbN ws X dst.
Proof.
 intros K Ev FD C0 F Em Late Old Fu Fr Eq.
 destruct (empty_contact n C G b (rowsRuns ws X) K Ev C0 F Em Old Fu) as (w & Act & Kp).
 assert (Fr1:freeAtT n FbN (rowsRuns ws X) C (@lin3h15_e505_step.line true (level n) C (markerAt 2 C,G,None,b) []) c).
 { refine (lin3x03_site.free_split n FbN T C _ c _ _ Fr _).
   unfold lin3h15_e505_step.line,lin3h15_e505_step.frame. cbn [lin3e34_tr.lvOf lin3e20_zone.runsZ]. rewrite Eq. reflexivity. }
 rewrite (@lin3h15_e525_plan.amount_at true) in Act. rewrite <-lin3h07_all.free_true in Fr1.
 destruct (lin3h92_walk.walk_budgetO true n FbN _ C _ c _ w FD
   (lin3x03_budget.budget_beforeU n C K ltac:(clear - FD;lia) ltac:(clear - Late;lia)) Fr1 Act) as (c1 & R1 & F1).
 rewrite lin3h07_all.free_true in F1.
 pose proof (ready_empty n C K F Ev Late) as (_ & Keep & _).
 pose proof (lin3x10_root.ready_any n C K F Late) as RA.
 destruct (lin3h70_root.bottom_readyL true (level n) (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap].
 destruct (lin3e716_iter.run_kept (lin3x10_root.onDate n C FbN) (low n) (seed n) (S C) (markerAt 2 (S C)) _ w c1 _ (lastTurnL (level n)) (lastTurnL (level n)-S C)
   (lin3x10_root.date_split n C FbN) (lin3x10_root.date_walks n C K RA FbN) V Rap
   (lin3e695_base.root_lined (level n) (PeanoNat.Nat.lt_le_incl _ _ K)) Keep (conj (le_n _) F1) Kp ltac:(clear - Late;lia)) as (T' & w' & dst & Run & [_ At] & [I Wd]).
 rewrite (lin3x03_site.last_countU n (S C) Late) in I,Wd.
 replace (S C+(lastTurnL (level n)-S C)) with (lastTurnL (level n)) in At,I,Wd by (clear - Late;lia).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ R1 Run)|]. exists T',w'. exact (conj At (conj I Wd)).
Qed.
Lemma even_row n m t0 : t0=0 \/ t0=2 -> exists G b,cutRow n m t0=(markerAt 2 (cutDate m t0),G,None,b).
Proof.
 intros [->| ->].
 - replace (markerAt 2 (cutDate m 0)) with (2*m+4+2) by (unfold lin3e259_index.markerAt,lin3x03_mid.cutDate;apply (Nat.div_unique _ 2 _ 1);clear;lia).
   eexists _,_. reflexivity.
 - replace (markerAt 2 (cutDate m 2)) with (S (2*m+4+2)) by (unfold lin3e259_index.markerAt,lin3x03_mid.cutDate;apply (Nat.div_unique _ 2 _ 1);clear;lia).
   eexists _,_.
   change (cutRow n m 2) with (@lin3h15_e505_step.advance true (level n) (S (2*((2*m+4)+2))) (@lin3h15_e505_step.advance true (level n) (2*((2*m+4)+2))
     (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true (level n) (2*m+4))))).
   rewrite lin3h99_nine.two_adv. reflexivity.
Qed.
Lemma even_date m t0 : t0=0 \/ t0=2 -> cutDate m t0 mod 2=0.
Proof.
 intros [->| ->];unfold lin3x03_mid.cutDate.
 - replace (2*(2*m+4+2)+0) with ((2*m+6)*2) by (clear;lia). apply Nat.Div0.mod_mul.
 - replace (2*(2*m+4+2)+2) with ((2*m+7)*2) by (clear;lia). apply Nat.Div0.mod_mul.
Qed.
Theorem root_empty n m t0 : 7<=level n -> level n<=16*m+43 -> t0=0 \/ t0=2 -> emptyRootAt n m t0 ->
 (forall Q,Q<cutDate m t0 -> lin3h05_origin.roomAtO true n Q) ->
 lin3w09_root.rootPart n m (S (cutDate m t0)) (emptyRow n m t0).
Proof.
 intros K HD T0 (Lim & Over & Em & Late) Room FbN ws X c (T1 & post1 & Fr & Y & W2).
 assert (T3:t0<=3) by (clear - T0;lia).
 assert (C0:0<cutDate m t0) by (unfold lin3x03_mid.cutDate;clear;lia).
 assert (F:lin3h68_root.firstOverL true (level n) (cutDate m t0)) by (split;[exact Lim|exact Over]).
 destruct (lin3x03_root.root_quietC n m t0 T3 HD K Lim Room FbN T1 post1 c Y Fr) as (c3 & Run3 & (Far & _ & Fu & So)).
 fold (cutRow n m t0) in Far,Fu. unfold emptyRow.
 destruct (even_row n m t0 T0) as (G & b & E).
 change (freeAtT n FbN T1 (cutDate m t0) (@lin3h15_e505_step.line true (level n) (cutDate m t0) (cutRow n m t0) post1) c3) in Far.
 change (@lin3h15_e505_step.fundsAt true (level n) (cutDate m t0) (cutRow n m t0)) in Fu.
 rewrite E in Far,Fu |- *.
 assert (I0:lin3e664_solid.intact (low n) (seed n) (cutDate m t0) (markerAt 2 (cutDate m t0))).
 { unfold lin3e664_solid.intact. rewrite lin3h90_root.bottom_writesL;[exact So|clear - K;lia|exact C0]. }
 assert (FD:lin3h05_origin.first_dateO true (level n)<=cutDate m t0).
 { exact (lin3x03_site.date_early n (cutDate m t0) K Lim Over). }
 destruct (empty_refusal n (cutDate m t0) G b FbN ws X T1 post1 c3 K (even_date m t0 T0) FD C0 F Em Late I0 Fu Far W2) as (dst & Run4 & At).
 exists dst. split;[exact (evstep_trans _ _ _ _ Run3 (progress_evstep _ _ _ Run4))|exact At].
Qed.
Theorem empty_ready n m t0 : 7<=level n -> t0=0 \/ t0=2 -> emptyRootAt n m t0 -> lin3x08_ready.rootReady n (S (cutDate m t0)).
Proof. intros K T0 (Lim & Over & _ & Late). exact (ready_empty n _ K (conj Lim Over) (even_date m t0 T0) Late). Qed.
End lin3x31_empty.

Module lin3x31_guard.
Import Znumtheory Zpow_facts lin3e27_merge lin3e35_kap lin3e9_unit lin3f10_guard lin3e221_loop lin3e93_sweep lin3e223_place lin3e512_turn
 lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e42_fast lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Notation p4 := lin3e93_sweep.p4.
Local Opaque lin3e227_relay.balanceAt.
Lemma held_range n C : 7<=level n -> lin3h68_root.firstOverL true (level n) C -> lin3h68_root.rootEmptyL true (level n) C ->
 (0<=valueAt (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) C (markerAt 2 C)<=APz (upperP (level n)))%Z.
Proof.
 intros K F [_ X]. split;[|exact X].
 pose proof (lin3x08_ready.spentL true (level n) C K F) as Sp. cbv zeta in Sp.
 destruct (lin3h70_root.bottom_readyL true (level n) (PeanoNat.Nat.lt_le_incl _ _ K)) as [_ Rap]. destruct Rap as (_ & _ & M0 & _).
 clear - Sp M0. lia.
Qed.
Lemma middle_big ka y : 7<=ka -> (0<=y)%Z -> (65*p4 (upperP ka)+4<=Z.of_N (lin3e735_fee.middleFee (upperP ka) y))%Z.
Proof.
 intros K Y0. pose proof (lin3e42_fast.regA_PL ka 1 ltac:(clear - K;lia)) as RA. change (lin3e42_fast.RegA (upperP ka)) in RA.
 pose proof (lin3e722_cap.og_full (upperP ka) RA) as O. cbv zeta in O.
 pose proof (lin3e38_sz.A_big (upperP ka) (proj1 RA)) as Ab.
 unfold lin3e735_fee.middleFee. rewrite lin3x10_leanroot.p4_pow.
 revert Y0 O Ab. generalize (lin3e27_merge.OGc (S (upperP ka)) (KR (upperP ka)) true),(4^Z.of_nat (upperP ka))%Z.
 intros o A Y0 O Ab. rewrite Z2N.id by nia. nia.
Qed.
Section Slots.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Hypothesis K : 7<=ka.
Lemma reg_up : lin3e38_sz.RegSz (upperP ka).
Proof. exact (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia)). Qed.
Lemma big_up : 128<=upperP ka.
Proof.
 pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as S1. revert S1. unfold upperP,Pnx,PK. generalize (P0K ka). clear. intros. lia.
Qed.
Theorem empty_slot0 : lin3x31_empty.emptyRootAt n m 0 ->
 lin3i42_link.botOKG (dP d0) (FE,3) (lin3x31_empty.emptyRow n m 0) /\ lin3x07_lend.frontV (lin3x31_empty.emptyRow n m 0)=(FV,3).
Proof.
 intros (Lim & Over & Em & _). pose proof (held_range n _ K (conj Lim Over) Em) as X.
 assert (Ec:lin3x03_mid.cutDate m 0=S (4*m+11)) by (unfold lin3x03_mid.cutDate;clear;lia).
 pose proof (proj1 (lin3x15_rootz.root_slot n m K ltac:(intros Q H;apply Lim;rewrite Ec;clear - H;lia))) as Sl.
 unfold lin3x31_empty.emptyRow.
 change (lin3x03_mid.cutRow n m 0) with (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true ka (2*m+4))) in Sl |- *.
 destruct Sl as [T _]. cbn [lin3x31_empty.emptySlot startRow]. rewrite lin3v15_empty.extra_hold. change (dP d0) with (upperP ka) in T |- *.
 revert T X. generalize (@lin3h17_e512_turn.refund true ka (2*m+4)),(valueAt d0 (@lin3h15_e504_hist.due true ka 0) (lin3x03_mid.cutDate m 0) (markerAt 2 (lin3x03_mid.cutDate m 0))).
 intros G x [[G0 G1] Gr] X. pose proof reg_up as R.
 pose proof (lin3f54_fee.next_scale (upperP ka)) as S4. pose proof (lin3e714_train.big_price (upperP ka) big_up) as B.
 assert (Lo:(64*p4 (upperP ka)+4<=Z.of_N G)%Z) by (clear - G0 S4 B;lia).
 destruct (lin3v15_empty.hold_cap (upperP ka) G x R Lo X) as [_ [H0 H1]]. pose proof (lin3v15_empty.hold_res (upperP ka) G x R Lo X) as Hr.
 split.
 - split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|]. unfold lin3i42_link.feeRange. clear - H0 H1 G0 G1 S4 B. lia.
 - unfold lin3x07_lend.frontV. cbn [lin3i42_link.botG fst snd]. rewrite Hr,Gr. reflexivity.
Qed.
Theorem empty_slot2 : lin3x31_empty.emptyRootAt n m 2 ->
 lin3i42_link.botOKG (dP d0) (FE,3) (lin3x31_empty.emptyRow n m 2) /\ lin3x07_lend.frontV (lin3x31_empty.emptyRow n m 2)=(F1,3).
Proof.
 intros (Lim & Over & Em & _). pose proof (held_range n _ K (conj Lim Over) Em) as X.
 assert (Ec:lin3x03_mid.cutDate m 2=S (4*m+13)) by (unfold lin3x03_mid.cutDate;clear;lia).
 assert (Lm:forall Q,Q<=4*m+13 -> RLt ka Q) by (intros Q H;apply Lim;rewrite Ec;clear - H;lia).
 pose proof (proj1 (lin3x14_rootg.root_slot n m K Lm)) as Sl.
 pose proof (lin3h99_price.early_gen ka (2*(2*m+4)+5) K ltac:(clear;lia) (Lm (2*(2*m+4)+5) ltac:(clear;lia))) as [Y0 _].
 replace (markerAt 2 (2*(2*m+4)+5)) with (S ((2*m+4)+2)) in Y0 by (unfold lin3e259_index.markerAt;apply (Nat.div_unique _ 2 _ 0);clear;lia).
 unfold lin3x31_empty.emptyRow. rewrite lin3x14_rootg.root_form,lin3h99_nine.two_adv in Sl |- *.
 cbn [lin3x31_empty.emptySlot]. rewrite lin3v15_empty.extra_hold. change (dP d0) with (upperP ka) in Sl |- *.
 pose proof (middle_big ka _ K Y0) as Big.
 cbn [lin3i42_link.botOKG] in Sl. destruct Sl as (_ & D4 & Ga & Pb & Ch & Rb).
 revert Ga Pb Rb Big X.
 generalize (lin3e735_fee.middleFee (upperP ka) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due true ka (2*(2*m+4)+5)) (S ((2*m+4)+2)))),
  (valueAt d0 (@lin3h15_e504_hist.due true ka 0) (lin3x03_mid.cutDate m 2) (markerAt 2 (lin3x03_mid.cutDate m 2))).
 intros G x [[G0 G1] Gr] Pb Rb Big X. pose proof reg_up as R.
 pose proof (lin3e714_train.big_price (upperP ka) big_up) as B.
 destruct (lin3v15_empty.hold_cap (upperP ka) G x R ltac:(clear - Big B;lia) X) as [_ [H0 H1]].
 pose proof (lin3v15_empty.hold_res (upperP ka) G x R ltac:(clear - Big B;lia) X) as Hr.
 split;[|reflexivity]. split;[reflexivity|]. split;[reflexivity|].
 split;[|exact (conj Pb (conj Ch Rb))]. split;[clear - H0 H1 Big G1 B;lia|]. rewrite Hr. exact Gr.
Qed.
End Slots.
Local Transparent lin3e675_zero.fitsRow.
Section Line.
Variables (n C:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Hypothesis K : 7<=ka.
Hypothesis Empty : lin3h68_root.rootEmptyL true ka C.
Lemma under_all j : j<=C/2 -> (valueAt d0 r0 C j<=APz (dP d0))%Z.
Proof.
 intro J. destruct Empty as [Ev X]. rewrite (proj1 (lin3x10_root.half_even C Ev)) in X. destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)) as [V _].
 pose proof (Nat.Div0.mul_div_le C 2) as H.
 refine (Z.le_trans _ _ _ (lin3e573_order.mark_order d0 r0 C j C (C/2) (proj1 V) (proj1 (proj2 (proj2 V))) _ _ (le_n _) J) X);clear - J H;lia.
Qed.
End Line.
End lin3x31_guard.

Module lin3x08_plug.
Import Znumtheory Zpow_facts lin3e221_loop lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation rootReady := lin3x08_ready.rootReady.
Local Notation cutDate := lin3x03_mid.cutDate.
Local Notation cutRow := lin3x03_mid.cutRow.
Local Opaque lin3e227_relay.balanceAt.
Theorem root_ready n m t0 : t0<=3 -> 7<=level n -> level n<=16*m+43 ->
 (forall Q,Q<cutDate m t0 -> @lin3h17_e546_gate.rootLimit true (level n) Q) ->
 (forall Q,Q<cutDate m t0 -> lin3h05_origin.roomAtO true n Q) ->
 rootReady n (cutDate m t0) -> lin3w09_root.rootPart n m (cutDate m t0) (cutRow n m t0).
Proof.
 intros T0 K HD Lim Room RR FbN ws X c (T1 & post1 & Fr & Y & W2).
 destruct (lin3x03_root.root_quietC n m t0 T0 HD K Lim Room FbN T1 post1 c Y Fr) as (c3 & Run3 & (Far & O & _ & So)).
 assert (I0:lin3e664_solid.intact (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) (cutDate m t0) (lin3e259_index.markerAt 2 (cutDate m t0))).
 { unfold lin3e664_solid.intact. rewrite lin3h90_root.bottom_writesL;[exact So|clear - K;lia|unfold lin3x03_mid.cutDate;clear;lia]. }
 destruct (lin3x08_root.ready_refusal n (cutDate m t0) (cutRow n m t0) K RR FbN T1 post1 c3 ws X ltac:(unfold lin3x03_mid.cutDate;clear;lia)
   O I0 Far W2) as (dst & Run4 & At).
 exists dst. split;[exact (evstep_trans _ _ _ _ Run3 Run4)|exact At].
Qed.
Lemma date_one m : 2*(2*m+4+2)+1=4*m+13. Proof. clear. lia. Qed.
Lemma date_two m : cutDate m 2=S (4*m+13). Proof. unfold lin3x03_mid.cutDate. clear. lia. Qed.
Lemma odd_one m : (4*m+13) mod 2=1.
Proof. replace (4*m+13) with (1+(2*m+6)*2) by (clear;lia). rewrite Nat.Div0.mod_add. reflexivity. Qed.
End lin3x08_plug.

Module lin3x10_mergeroot.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3d25_window lin3e9_unit lin3e221_loop lin3e223_place lin3h05_origin lin3e512_turn
 lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr lin3e525_tick lin3h15_base lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation markerAt := lin3e259_index.markerAt.
Local Opaque lin3e227_relay.balanceAt.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due true (level n) 0).
Lemma toll_three P : lin3e38_sz.RegSz P -> (lin3e227_upper.tollL P<=3*AP P)%Z.
Proof.
 intro R. pose proof (lin3e38_sz.AP_R P R) as A. pose proof (lin3e38_sz.UK_R P R) as B. pose proof (lin3e108_end.UKg_C P) as U.
 pose proof (lin3e38_sz.L_A P R) as L. pose proof (lin3e38_sz.n_A P R) as N0. pose proof (lin3e38_sz.A_big P R) as Bg.
 change (lin3e227_upper.tollL P) with (lin3d25_window.UoN P+lin3s6_kd.KdC P)%Z. lia.
Qed.
Lemma early_bounds n C : 7<=level n -> lin3h68_root.firstOverL true (level n) C -> C mod 2=1 -> lin3x10_root.leanAtRoot n C ->
 forall i,i<markerAt 2 C -> (dlo (low n)<=lin3e573_order.valueAt (low n) (seed n) C i<=AP (dP (low n)))%Z.
Proof.
 intros K F Odd Pr i I. set (k:=level n) in *.
 destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap].
 pose proof (lin3h70_root.bottom_ageL true k C K F) as Age. unfold lin3h15_base.first_date in Age. change (@lin3h15_base.irr true) with true in Age.
 pose proof V as (D & Reg & Cap & Low).
 assert (MC:markerAt 2 C=S (C/2) /\ C/2<C /\ C/2<=C-1 /\ C=S (C-1)).
 { unfold lin3e259_index.markerAt. pose proof (Nat.div_mod C 2 ltac:(discriminate)) as E. rewrite Odd in E.
   assert ((C+1)/2=S (C/2)) by (symmetry;apply (Nat.div_unique _ 2 _ 0);lia). lia. }
 destruct MC as (E1 & E2 & E3 & E4).
 split;[exact (lin3e669_align.floor_value _ _ C i V ltac:(lia))|].
 refine (Z.le_trans _ _ _ (lin3e573_order.mark_order _ _ C i C (C/2) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) _).
 unfold lin3x10_root.leanAtRoot in Pr. fold k in Pr. rewrite E1 in Pr. cbv zeta in Pr.
 rewrite (lin3e717_cap.mark_across _ _ C (C/2) D E2) in Pr.
 pose proof (lin3e665_align.aged_mark (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) (C-1) (C/2) D E3) as Ag. rewrite <-E4 in Ag.
 pose proof (lin3e669_align.floor_value _ _ (C-1) (C/2) V E3) as Fl.
 pose proof (proj1 (proj2 (proj2 (proj2 D)))) as LO.
 destruct Rap as (Lam & Kap & _). pose proof (toll_three _ Reg) as T3. change (dP (lin3e257_measured.lowD k 3)) with (upperP k) in T3 |- *.
 revert Ag Pr. generalize (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) C (C/2)). revert Fl.
 generalize (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) (C-1) (C/2)). intros w Fl v Ag Pr.
 assert (W0:(0<=w)%Z) by (exact (Z.le_trans _ _ _ LO Fl)).
 assert (X:(16*w<=v)%Z) by (clear - Ag Lam Kap W0;nia). clear - X Pr T3 W0. lia.
Qed.
Lemma early_paid n C : 7<=level n -> lin3h68_root.firstOverL true (level n) C -> C mod 2=1 -> lin3x10_root.leanAtRoot n C ->
 lin3e594_pass.paidSteps (low n) (seed n) C (markerAt 2 C) /\ lin3e664_solid.intact (low n) (seed n) (S C) (markerAt 2 C).
Proof.
 intros K F Odd Pr. pose proof (early_bounds n C K F Odd Pr) as B. set (k:=level n) in *.
 destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V _].
 pose proof (proj1 (proj2 (proj2 (proj2 (proj1 V))))) as LO.
 destruct (lin3e323_land.bottom_ledger k 3 ltac:(clear - K;lia)) as (_ & _ & _ & _ & Gap).
 split.
 - intros i I. split;[exact (Z.le_trans _ _ _ LO (proj1 (B i I)))|].
   exact (lin3x08_tick.bottom_landL true k C C i K F (le_n _) (Nat.lt_le_incl _ _ I) (B i I)).
 - unfold lin3e664_solid.intact,lin3e544_head.solid,lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by (clear;lia).
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. exact (Gap _ (B i ltac:(clear - I;lia))).
Qed.
Lemma half_odd C : C mod 2=1 -> S C/2=markerAt 2 C.
Proof. intro E. unfold lin3e259_index.markerAt. rewrite Nat.add_1_r. reflexivity. Qed.
End lin3x10_mergeroot.

Module lin3xt1_lroot.
(* The line's occupied root at the date 4m+13 with the contact in the band low or high of lin3xt1_lscan: the visit at the root (band_step, band_refusal)
   and the root as a part of the level (root_band). *)
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3e512_turn lin3h15_e504_hist
 lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr lin3h15_e505_clock lin3e288_reserve lin3e505_clock lin3e525_tick lin3h15_e505_step
 lin3h16_e511_scale lin3h17_e512_turn lin3h17_e546_gate lin3h18_cycle.
Local Open Scope nat_scope.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation rootReady := lin3x08_ready.rootReady.
Local Opaque lin3e227_relay.balanceAt.
Section Occ.
Variables (n:nat) (m:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation paidRoot D := (lv up (lin3e525_tick.afterCarry up (@due true (level n) (2*D+3))
  (@lin3h15_e504_class.writes true (level n) (2*D+3) (S (S D))) (@lin3h16_e507_seq.fee true (level n) D))).
Local Notation DL := (2*m+4).
Local Notation CR := (2*(DL+2)+1).
Local Notation row t := (@lin3x03_quiet.quietRow true ka (2*(DL+2)) (startRow (DL+2) (rfd DL)) t).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Hypothesis K : 7<=ka.
Hypothesis HD : ka<=16*m+43.
Hypothesis Lim : forall Q, Q<CR -> @rootLimit true ka Q.
Hypothesis Room : forall Q, Q<CR -> lin3h05_origin.roomAtO true n Q.
Hypothesis Over : ~ @rootLimit true ka CR.
Hypothesis Price : lin3xt1_lscan.bandL true ka CR.
Hypothesis Late : S CR<lastTurnL ka.
Lemma band_over : lin3h68_root.firstOverL true ka CR.
Proof. split;[intros q Hq;exact (Lim q Hq)|exact Over]. Qed.
Lemma band_odd : CR mod 2=1.
Proof. exact (proj1 Price). Qed.
Lemma band_ready : rootReady n (S CR).
Proof. exact (lin3x08_ready.ready_after n CR K band_over band_odd Late). Qed.
Lemma band_slot : exists a:Z,(0<=a)%Z /\ lin3e288_reserve.rich up (rfd DL) /\
 row 1=(markerAt 2 CR,lin3e525_tick.sixGap up,Some (lin3e288_reserve.hold up (rfd DL) a),@None N).
Proof.
 exists (lin3e257_gate.outR d0 (@due true ka (2*(DL+2))) (DL+2)).
 assert (K7:7<=ka) by (clear - K;lia).
 split;[|split].
 - destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K7)) as [V _].
   assert (E:lin3e257_gate.outR d0 (@due true ka (2*(DL+2))) (DL+2)=lin3e573_order.valueAt d0 r0 (2*(DL+2)) (DL+2)).
   { rewrite <-(lin3h70_root.bottom_cashL true ka (2*(DL+2))) by (clear - K;lia). reflexivity. }
   rewrite E. pose proof (lin3e669_align.floor_value d0 r0 (2*(DL+2)) (DL+2) V ltac:(clear;lia)) as X.
   pose proof (proj1 V) as (_ & _ & _ & LO & _). exact (Z.le_trans _ _ _ LO X).
 - apply (@lin3h18_call.refund_rich true ka DL K7).
   apply Lim. clear. lia.
 - assert (E:markerAt 2 CR=S (DL+2)).
   { unfold lin3e259_index.markerAt. replace (CR+1) with (S (DL+2)*2) by (clear;lia). apply Nat.div_mul. discriminate. }
   rewrite E. unfold lin3x03_quiet.quietRow,lin3h15_e505_step.advance,lin3e257_budget.localNext,lin3e512_turn.startRow,hold,sixGap. cbv beta iota zeta. change (lin3e41_tow.dP d0) with up. reflexivity.
Qed.
Lemma band_row : @advance true ka CR (row 1)=row 2.
Proof. exact (eq_sym (lin3x03_quiet.quiet_last ka 1 _ _)). Qed.
Theorem band_step (FbN:N) (T:list run) (post:list lev) (c:Q*tape) :
 lin3x03_root.rootAtC n m 1 FbN T post c ->
 exists dst,c -[tm]->+ dst /\ freeAtT n FbN T (S CR) (@lin3h15_e505_step.line true ka (S CR) (row 2) post) dst /\
  lin3e505_clock.ordinary (S CR) (row 2) /\ lin3e664_solid.intact d0 r0 (S CR) (markerAt 2 (S CR)).
Proof.
 intros (Far & O & Fu & _). destruct band_slot as (a & A0 & Rich & Er).
 assert (Hg:(4100<=lin3e288_reserve.hold up (rfd DL) a)%N).
 { unfold lin3h15_e505_step.fundsAt in Fu. rewrite Er in Fu. exact (proj1 (proj2 Fu)). }
 destruct (lin3xt1_lscan.band_walk true ka CR (rfd DL) a post T K band_over Price Rich A0 Hg) as [Act So].
 rewrite <-Er,band_row in Act.
 rewrite <-lin3h07_all.free_true in Far.
 assert (FD:lin3h05_origin.first_dateO true ka<=CR).
 { exact (lin3x03_site.date_early n CR K Lim Over). }
 rewrite (@lin3h15_e525_plan.amount_at true) in Act.
 destruct (lin3h92_walk.walk_budgetO true n FbN T CR _ c T _ FD
   (lin3x03_budget.budget_beforeU n CR K ltac:(clear - FD;lia) ltac:(clear - Late;lia)) Far Act) as (dst & Run & Fr).
 rewrite lin3h07_all.free_true in Fr.
 exists dst. split;[exact Run|]. split;[exact Fr|].
 split;[|rewrite (lin3x05_slot.mark_odd CR band_odd);exact So].
 pose proof (@lin3h15_e505_clock.next_ordinary true ka CR (row 1) O) as O2. rewrite band_row in O2. exact O2.
Qed.
Theorem band_refusal (FbN:N) (T:list run) (post:list lev) (c:Q*tape) ws X :
 @rowReady true ka DL (rfd (DL-2)) ->
 freeAtT n FbN T (S (2*DL+3)) (paidRoot DL::post) c ->
 runsZ (Pnx up) post T=rowsRuns ws X ->
 exists dst,c -[tm]->+ dst /\ lin3x03_root.atRefusalV n (lin3x03_mid.cutDate m 2) (lin3x03_mid.cutRow n m 2) FbN ws X dst.
Proof.
 intros Y Fr W.
 destruct (lin3x03_root.root_quietC n m 1 ltac:(clear;lia) HD K Lim Room FbN T post c Y Fr) as (c1 & R1 & A1).
 destruct (band_step FbN T post c1 A1) as (c2 & R2 & F2 & O2 & S2).
 destruct (lin3x08_root.ready_refusal n (S CR) (row 2) K band_ready FbN T post c2 ws X ltac:(clear;lia) O2 S2 F2 W) as (dst & R3 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (evstep_progress_trans _ _ _ _ R1 R2) R3)|].
 unfold lin3x03_mid.cutRow,lin3x03_mid.cutDate. replace (2*(DL+2)+2) with (S CR) by (clear;lia). exact At.
Qed.
End Occ.
Local Notation cutDate := lin3x03_mid.cutDate.
Local Notation cutRow := lin3x03_mid.cutRow.
Definition bandAt n m : Prop :=
 (forall Q,Q<4*m+13 -> @lin3h17_e546_gate.rootLimit true (level n) Q) /\ ~ @lin3h17_e546_gate.rootLimit true (level n) (4*m+13) /\
 lin3xt1_lscan.bandL true (level n) (4*m+13) /\
 4*m+14<lin3h92_meter.lastTurnL (level n).
Theorem root_band n m : 7<=level n -> level n<=16*m+43 -> bandAt n m ->
 (forall Q,Q<4*m+13 -> lin3h05_origin.roomAtO true n Q) ->
 lin3w09_root.rootPart n m (cutDate m 2) (cutRow n m 2).
Proof.
 intros K HD (Lim & Over & Pr & Late) Room FbN ws X c (T1 & post1 & Fr & Y & W2).
 destruct (band_refusal n m K HD) with (FbN:=FbN) (T:=T1) (post:=post1) (c:=c) (ws:=ws) (X:=X) as (dst & Run & At).
 - rewrite lin3x08_plug.date_one. exact Lim.
 - rewrite lin3x08_plug.date_one. exact Room.
 - rewrite lin3x08_plug.date_one. exact Over.
 - rewrite lin3x08_plug.date_one. exact Pr.
 - rewrite lin3x08_plug.date_one. replace (S (4*m+13)) with (4*m+14) by (clear;lia). exact Late.
 - exact Y.
 - exact Fr.
 - exact W2.
 - exists dst. split;[exact (progress_evstep _ _ _ Run)|exact At].
Qed.
Lemma band_ready_at n m : 7<=level n -> bandAt n m -> rootReady n (cutDate m 2).
Proof.
 intros K (Lim & Over & _ & Late). rewrite lin3x08_plug.date_two. apply (lin3x08_ready.ready_after n (4*m+13) K).
 - split;[exact Lim|exact Over].
 - exact (lin3x08_plug.odd_one m).
 - replace (S (4*m+13)) with (4*m+14) by (clear;lia). exact Late.
Qed.
End lin3xt1_lroot.

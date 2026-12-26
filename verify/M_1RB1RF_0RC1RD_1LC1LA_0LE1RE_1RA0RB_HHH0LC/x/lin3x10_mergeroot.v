From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3d25_window lin3e108_end lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e323_base lin3e323_land lin3e34_tr lin3e38_sz lin3e41_tow lin3e512_turn lin3e525_tick lin3e530_ledger lin3e544_head lin3e573_order lin3e594_pass lin3e594_prefix lin3e664_solid lin3e665_align lin3e669_align lin3e672_lean lin3e717_cap lin3e9_unit lin3f27_fold lin3h05_origin lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate lin3h68_root lin3h70_root lin3h90_root lin3h92_meter lin3r_rules lin3s6_kd lin3w09_root lin3x03_quiet lin3x03_root lin3x03_site lin3x05_slot lin3x08_ready lin3x08_tick lin3x10_contact lin3x10_root.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3d25_window.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e221_loop lin3e223_place lin3h05_origin lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3h15_base lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation passGaps := lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation up n := (upperP (level n)).
Definition priceAt n C : Z := lin3e573_order.valueAt (low n) (seed n) C (markerAt 2 C).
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
 destruct (lin3h70_root.bottom_readyL true k K) as [V Rap].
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
 destruct (lin3h70_root.bottom_readyL true k K) as [V _].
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
Definition debris n K x g (R:list run) : list run :=
 lin3x10_contact.mergeDebris (up n) K x g R.
Theorem merge_contact n C K g (T:list run) post :
 7<=level n -> 0<C -> C mod 2=1 -> lin3h68_root.firstOverL true (level n) C -> lin3x10_root.leanAtRoot n C ->
 lin3e664_solid.intact (low n) (seed n) C (markerAt 2 C) -> lin3x10_contact.mergeDrop (low n) (priceAt n C) g K ->
 lin3x10_root.contactAt n C (trailRuns [lin3e525_tick.sixGap (up n)] (debris n K (priceAt n C) g (runsZ (Pnx (up n)) post T)))
  (runsZ (Pnx (up n)) post T) [(passGaps (low n) (seed n) C (markerAt 2 C)++[lin3e525_tick.sixGap (up n)],Some g,None)].
Proof.
 intros K7 C0 Odd F Pr Old MD. destruct (early_paid n C K7 F Odd Pr) as [Pay New].
 destruct (lin3h70_root.bottom_readyL true (level n) K7) as [V _].
 assert (MC:markerAt 2 C<=C).
 { unfold lin3e259_index.markerAt. pose proof (Nat.Div0.mul_div_le (C+1) 2) as X. clear - X C0. lia. }
 pose proof (lin3x10_contact.slot_lean_merge (low n) (seed n) C (markerAt 2 C) K g None (runsZ (Pnx (up n)) post T) V MC Old Pay Pr MD) as W.
 exists (lin3e672_lean.afterLean (low n) (seed n) C (markerAt 2 C)),(debris n K (priceAt n C) g (runsZ (Pnx (up n)) post T)).
 rewrite (half_odd C Odd). split.
 - rewrite <-(lin3h70_root.bottom_cashL true (level n) C) by (clear - K7;lia). exact W.
 - split;[exact New|]. unfold lin3e672_lean.afterLean. cbn [lin3e20_zone.runsZ lin3e20_zone.runsA lin3e20_zone.runsB].
   rewrite lin3e323_base.split_trail. reflexivity.
Qed.
Definition mergeRootAt (n m K:nat) (g:N) : Prop :=
 (forall Q,Q<4*m+13 -> @lin3h17_e546_gate.rootLimit true (level n) Q) /\ ~ @lin3h17_e546_gate.rootLimit true (level n) (4*m+13) /\
 lin3x10_root.leanAtRoot n (4*m+13) /\ 4*m+14<lastTurnL (level n) /\
 @lin3x03_quiet.quietRow true (level n) (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true (level n) (2*m+4))) 1
   =(markerAt 2 (4*m+13),lin3e525_tick.sixGap (up n),Some g,@None N) /\
  lin3x10_contact.mergeDrop (low n) (priceAt n (4*m+13)) g K.
Theorem root_merge n m K g : 7<=level n -> level n<=16*m+43 -> mergeRootAt n m K g ->
 (forall Q,Q<4*m+13 -> lin3h05_origin.roomAtO true n Q) ->
 forall (FbN:N) ws X (c:Q*tape),lin3w09_root.callEnd n m FbN ws X c ->
 exists dst,c -[tm]->* dst /\
  lin3x03_root.atRefusalV n (4*m+14) (markerAt 2 (4*m+13),lin3e525_tick.sixGap (up n),None,None) FbN []
   (debris n K (priceAt n (4*m+13)) g (rowsRuns ws X)) dst.
Proof.
 intros K7 HD (Lim & Over & Pr & Late & Er & MD) Room. intros FbN ws X c (T1 & post1 & Fr & Y & W2).
 assert (Ec:4*m+13=2*(2*m+4+2)+1) by (clear;lia).
 assert (Lim2:forall Q,Q<2*(2*m+4+2)+1 -> @lin3h17_e546_gate.rootLimit true (level n) Q) by (rewrite <-Ec;exact Lim).
 assert (Room2:forall Q,Q<2*(2*m+4+2)+1 -> lin3h05_origin.roomAtO true n Q) by (rewrite <-Ec;exact Room).
 destruct (lin3x03_root.root_quietC n m 1 ltac:(clear;lia) HD K7 Lim2 Room2 FbN T1 post1 c Y Fr) as (c3 & Run3 & (Far & O & _ & So)).
 rewrite <-Ec in Far,O,So. rewrite Er in Far.
 assert (F:lin3h68_root.firstOverL true (level n) (4*m+13)) by (split;[exact Lim|exact Over]).
 assert (Odd:(4*m+13) mod 2=1).
 { replace (4*m+13) with (1+(2*m+6)*2) by (clear;lia). rewrite Nat.Div0.mod_add. reflexivity. }
 assert (Old:lin3e664_solid.intact (low n) (seed n) (4*m+13) (markerAt 2 (4*m+13))).
 { unfold lin3e664_solid.intact. rewrite lin3h90_root.bottom_writesL;[exact So|clear - K7;lia|clear;lia]. }
 assert (Sc:S (4*m+13)=4*m+14) by (clear;lia).
 pose proof (lin3x10_root.ready_any n (4*m+13) K7 F ltac:(rewrite Sc;exact Late)) as RR.
 destruct (lin3x10_root.over_refusal n (4*m+13) (trailRuns [lin3e525_tick.sixGap (up n)] (debris n K (priceAt n (4*m+13)) g (runsZ (Pnx (up n)) post1 T1))) K7 RR FbN (runsZ (Pnx (up n)) post1 T1)
   [(passGaps (low n) (seed n) (4*m+13) (markerAt 2 (4*m+13))++[lin3e525_tick.sixGap (up n)],Some g,None)] c3
   (lin3x03_site.date_early n (4*m+13) K7 Lim Over)) as (dst & Run4 & At).
 - refine (lin3x03_site.free_split n FbN T1 (4*m+13) _ c3 _ _ Far _).
   assert (W:lin3e594_prefix.saved (low n) (seed n) (4*m+13) (markerAt 2 (4*m+13))=@lin3h15_e504_class.writes true (level n) (4*m+13) (markerAt 2 (4*m+13))).
   { apply lin3h90_root.bottom_writesL;[clear - K7;lia|clear;lia]. }
   unfold lin3e594_prefix.passGaps. rewrite W. unfold lin3h15_e505_step.line,lin3h15_e505_step.frame.
   cbn [lin3e34_tr.lvOf lin3e20_zone.runsZ]. reflexivity.
 - exact (merge_contact n (4*m+13) K g T1 post1 K7 ltac:(clear;lia) Odd F Pr Old MD).
 - exists dst. split;[exact (evstep_trans _ _ _ _ Run3 (progress_evstep _ _ _ Run4))|].
   rewrite W2 in At. destruct At as (T2 & post2 & A1 & A2 & A3). exists T2,post2. split;[exact A1|]. split;[exact A2|].
   rewrite Sc in A3. replace (markerAt 2 (4*m+14)) with ((4*m+14)/2).
   + exact A3.
   + rewrite <-Sc. rewrite (half_odd _ Odd). symmetry. exact (lin3x05_slot.mark_odd _ Odd).
Qed.
Lemma merge_ready n m K g : 7<=level n -> mergeRootAt n m K g -> lin3x08_ready.rootReady n (4*m+14).
Proof.
 intros K7 (Lim & Over & _ & Late & _). replace (4*m+14) with (S (4*m+13)) by (clear;lia).
 apply (lin3x08_ready.ready_after n (4*m+13) K7).
 - split;[exact Lim|exact Over].
 - replace (4*m+13) with (1+(2*m+6)*2) by (clear;lia). rewrite Nat.Div0.mod_add. reflexivity.
 - replace (S (4*m+13)) with (4*m+14) by (clear;lia). exact Late.
Qed.

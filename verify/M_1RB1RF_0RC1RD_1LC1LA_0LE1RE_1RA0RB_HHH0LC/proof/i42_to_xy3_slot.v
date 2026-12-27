(* 17 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e105_to_e707_train e110_to_h08_path e115_to_e362_gate e17_to_f74_low e184_to_e227_upper
 e185_to_e650_third e202_to_i05_turn e20_to_ex5_tie e224_to_e483_uniform e227_to_e335_child e232_to_e493_land e239_to_e506_start e246_to_h10_exit
 e246_to_i25_sizes e259_to_i38_budget e27_to_e38_up e289_to_f80_f31_ten e305_to_e311_small e308_factor_to_test e309_factors_to_numbers e30_to_e40_chk
 e318_to_e675_turn e343_to_e695_law e38_to_e579_speed e395_to_e761_measure e39_to_w08_pow e409_to_h50_bridge e426_to_f44_endv e445_to_i49_final
 e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e522_to_e566_weight e585_to_e684_depth
 e610_to_h07_all e645_to_x17_dig e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e679_to_e695_base
 e687_to_x04_spent e697_to_e698_second e697_to_h22_four e714_to_x04_gap e725_space_to_space e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot
 e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e774_to_xf2_cut e786_to_v10_fold e83_to_e89_tokj e89_to_e701_range
 ex6_to_h24_blank ex6u_to_i31_tower ex6u_to_xb1_scan ex6u_to_xt1_lscan exv_to_exv_rows f14_to_v07_marg f17_to_h93_rows f56_to_xe5_cut h09_to_h50_depth
 h20_to_h30_restart h23_to_h61_band h92_to_x75_band h94_to_x28_fser i02_to_v14_face i03_to_v13_slot i03_to_zf0_contact i04_to_w08_occ
 i12_to_w12_guards v04_band_to_bsite v06_to_v06_dates x07_to_x28_ftrail x28_to_x38_tsite.
From L3 Require lin3i43_mass.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation APz := lin3e9_unit.AP.

Module lin3i42_end.
Import Znumtheory Zpow_facts lin3b2_rle lin3e41_tow lin3e20_zone.
Local Open Scope nat_scope.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Opaque lin3e227_relay.balanceAt.
Fixpoint tieRows (l:list (ldat*Z*nat)) (z:list lev) : list lin3f27_fold.rowD :=
 match l with []=>[] | (d,r,u)::l'=>(d,r,u,u,lin3e551_read.visible z)::tieRows l' (List.tl z) end.
Fixpoint presentAll P (l:list (ldat*Z*nat)) (z:list lev) : Prop :=
 match l with []=>True | (d,r,u)::l'=>dP d=P /\ lin3e570_row.present d r u z /\ presentAll (Pnx P) l' (List.tl z) end.
Lemma tie_runs l : forall P z (R:list run), presentAll P l z ->
 runsZ P z R=rowsRuns (tieRows l z) (runsZ (lin3f27_fold.liftP (length l) P) (skipn (length l) z) R).
Proof.
 induction l as [|[[d r] u] l IH];intros P z R H.
 - reflexivity.
 - cbn [presentAll] in H. destruct H as (<- & Pz & Rest).
   cbn [tieRows lin3f27_fold.rowsRuns length lin3f27_fold.liftP].
   rewrite (lin3i42_zone.present_runs d r u z R Pz),(IH _ _ R Rest).
   destruct z as [|e z];[|reflexivity]. cbn [List.tl skipn]. destruct (length l);reflexivity.
Qed.
End lin3i42_end.

Module lin3v17_line.
Import lin3e41_tow lin3e20_zone lin3e223_place.
Local Notation profile := lin3e584_row.profile.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e699_guard.lastTurn lin3e712_rest.previousGaps.
Lemma lift_top k z j : k=z+7 -> j=3+z ->
 lin3f27_fold.liftP j (Pnx (lin3e223_place.upperP k))=dP (profile k (S z)).
Proof.
 intros K J. change (Pnx (lin3e223_place.upperP k)) with (lin3e38_lvl.PL k 2).
 rewrite lin3f63_eight.lift_PL,lin3e684_depth.price_at. f_equal. lia.
Qed.
End lin3v17_line.

Module lin3v20_mid.
Import Znumtheory Zpow_facts lin3e41_tow lin3e20_zone.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation tcnt := lin3i37_bridge.tcnt.
Local Notation tieOK := lin3i37_bridge.tieOK.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation risenOver := lin3i41_bridge.risenOver.
Local Notation rowP := lin3i25_sizes.rowP.
Local Notation profile := lin3e584_row.profile.
Local Notation tieRows := lin3i42_end.tieRows.
Local Notation presentAll := lin3i42_end.presentAll.
Local Notation liftP := lin3f27_fold.liftP.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Fixpoint tieL (l:rowsT) (qs:list nat) : list (ldat*Z*nat) :=
 match l with
 | [] => []
 | (d,r,h)::l' => (d,r,thirdDate (h+tcnt l' (List.tl qs))+List.hd 0 qs)::tieL l' (List.tl qs)
 end.
Fixpoint tieC (l:rowsT) (qs:list nat) : list lin3f27_fold.rowD :=
 match l with
 | [] => []
 | (d,r,h)::l' => let u:=thirdDate (h+tcnt l' (List.tl qs))+List.hd 0 qs in
    (d,r,u,u,cutFields d r (h+tcnt l' (List.tl qs)) (List.hd 0 qs))::tieC l' (List.tl qs)
 end.
Lemma tie_len l : forall qs, length (tieL l qs)=length l.
Proof. induction l as [|[[d r] h] l IH];intro qs;[reflexivity|]. cbn [tieL length]. rewrite IH. reflexivity. Qed.
Lemma skip_tl (A:Type) n (t:list A) : skipn (S n) t=skipn n (List.tl t).
Proof. destruct t as [|a t];[destruct n;reflexivity|reflexivity]. Qed.
Lemma tie_present l : forall qs P g u t w, tieOK l qs P g u -> risenOver l qs t w ->
 presentAll P (tieL l qs) t /\ skipn (length l) t=w /\ tieRows (tieL l qs) t=tieC l qs.
Proof.
 induction l as [|[[d r] h] l IH];intros qs P g u t w OK Rs.
 - cbn [risenOver] in Rs. subst w. repeat split.
 - cbn [tieOK] in OK. destruct OK as (EP & _ & _ & _ & _ & _ & _ & OK').
   cbn [risenOver] in Rs. destruct Rs as (Pz & Vz & Rs').
   destruct (IH _ _ _ _ _ _ OK' Rs') as (A & B & C).
   cbn [tieL tieC presentAll tieRows length]. rewrite skip_tl.
   split;[split;[symmetry;exact EP|split;[exact Pz|rewrite EP;exact A]]|].
   split;[exact B|]. rewrite Vz,C. reflexivity.
Qed.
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

Module lin3x03_mid.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e51_wakef lin3e221_loop lin3e223_place lin3h05_origin lin3e512_turn lin3e41_tow lin3e20_zone
 lin3e41_fin lin3e226_space lin3e525_tick lin3h17_e512_turn lin3h17_e546_gate lin3h22_values.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Definition cutDate (m t0:nat) : nat := 2*((2*m+4)+2)+t0.
Definition cutRow (n m t0:nat) : lin3e257_budget.fields :=
 @lin3x03_quiet.quietRow true (level n) (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true (level n) (2*m+4))) t0.
End lin3x03_mid.

Module lin3v17_lend.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3f10_guard lin3e221_loop lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Lemma line_kind_next (r:Z) n j i (B:lin3e756_step.sizes) s p (R:list run) Pc qf b M (c:Q*tape) :
 (1<=r<=r)%Z -> 3<=n -> lin3i22_rear.iceExp (S n) j ->
 lin3e626_kind.suffix s p=den R 0inf ->
 match s with
 | lin3e626_kind.FrozenV => lin3i22_rear.iceArithG (S n) j i false Pc qf p
 | _ => lin3i08_kind.endKind n i false B R Pc qf
 end ->
 (M<=p4 (lin3e769_width.upperLimit (level (S n)) i false-7))%Z -> c0 -[tm]->+ c ->
 lin3i03_meter.metAt M (S n) (fun s0=>lin3e727_six.funding r false Pc qf b s0) (den R) c ->
 exists dst,c -[tm]->+ dst /\ lin3i22_rear.nextAt n i false B dst.
Proof.
 intros Rr N2 (J1 & J2 & J3) Sf EA Cap Start At.
 destruct s as [one| | |].
 - exact (lin3v11_rear.kind_nextA r M n i false B R Pc qf b c ltac:(lia) EA Cap Start At).
 - exact (lin3v11_rear.kind_nextA r M n i false B R Pc qf b c ltac:(lia) EA Cap Start At).
 - exact (lin3v11_rear.kind_nextA r M n i false B R Pc qf b c ltac:(lia) EA Cap Start At).
 - destruct EA as (Ee & I0 & I7 & Q16 & Room & Q66 & HP & E1 & E2 & E3 & Al & Aff).
   change (lin3e769_width.upperLimit (level (S n)) i false) with (lin3e584_plan.altitude (level (S n)) (S i)) in Cap.
   pose proof (lin3i44_rear.met_releaseR r _ M (S n) Pc qf b R c ltac:(lia) Q16 Cap At) as MR.
   destruct (lin3v11_enter.ice_enterG r (S n) Pc qf _ b R c j _ i ltac:(unfold lin3f10_guard.rOK;lia) ltac:(lia) ltac:(unfold level;lia) Start
     Room Q66 Sf MR J1 J2 J3 HP E1 E2 E3 Al I0 I7 Aff (le_n _)) as (gd & src & Run & After & W).
   exists src. split;[exact Run|]. right. do 2 eexists. exact (conj After W).
Qed.
End lin3v17_lend.

Module lin3x07_lend.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e51_wakef lin3f10_guard lin3e221_loop lin3e93_sweep lin3e223_place lin3h15_e504_hist
 lin3e41_tow lin3e20_zone lin3e525_tick.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Section LineEnd.
Variable (rootRow:lin3e257_budget.fields).
Definition frontV : lin3i42_link.gfront := lin3i42_link.botG (FE,3) rootRow.
End LineEnd.
End lin3x07_lend.

Module lin3x08_ready.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e35_kap lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3h15_e504_hist
 lin3h15_e504_update lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3h15_base lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque lin3e227_relay.balanceAt.
Definition rootReady (n C:nat) : Prop :=
 let d0:=lin3e257_measured.lowD (level n) 3 in let r0:=@lin3h15_e504_hist.due true (level n) 0 in
 lin3h05_origin.first_dateO true (level n)<=C /\
 (forall t,lin3e716_iter.canKeep d0 r0 (C+t) (savedCount d0 r0 C (markerAt 2 C) t)) /\
 C<lastTurnL (level n).
Lemma ready_ordinary n C : 7<=level n -> lin3x07_site.rootDatesV n C -> rootReady n C.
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
Theorem next_gate (b:lin3h15_base.Line) k C :
 let d:=lin3e257_measured.lowD k 3 in let r:=@lin3h15_e504_hist.due b k 0 in
 7<=k -> lin3h68_root.firstOverL b k C -> C mod 2=1 ->
 lin3e675_zero.fitsRow d r (S C) (markerAt 2 (S C)) /\ lin3e663_drift.forced d r (S C).
Proof.
 intros d r K F Odd. destruct (lin3h70_root.bottom_readyL b k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A]. fold d in V,A. fold r in V.
 assert (M:markerAt 2 C<=C) by (unfold lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2) as X;
   pose proof (Nat.div_mod C 2 ltac:(lia)) as Y;clear - X Y Odd;lia).
 assert (H:(lin3e227_upper.tollL (dP d)<=lin3e570_row.rowPrice d r (S C))%Z).
 { change (lin3e227_upper.tollL (dP d)<=lin3e573_order.valueAt d r (S C) (S C/2))%Z.
   replace (S C/2) with (markerAt 2 C) by (unfold lin3e259_index.markerAt;rewrite Nat.add_1_r;reflexivity).
   exact (lin3e696_rise.large_next d r C _ V A ltac:(change (50<=68317413376)%Z;lia) M (spentL b k C K F)). }
 pose proof (proj2 (lin3e695_edge.first_iff d r (S C) V A) H) as T.
 split;[|exact (lin3e695_edge.forced_fit d r _ A T)].
 rewrite (lin3x05_slot.mark_odd C Odd). unfold lin3e259_index.markerAt. rewrite Nat.add_1_r. exact T.
Qed.
Lemma ready_after n C : 7<=level n -> lin3h68_root.firstOverL true (level n) C -> C mod 2=1 -> S C<lastTurnL (level n) -> rootReady n (S C).
Proof.
 intros K F Odd Late. set (k:=level n) in *.
 destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap].
 pose proof (lin3h70_root.bottom_ageL true k C K F) as Age.
 destruct (next_gate true k C K F Odd) as [Fit Force].
 split.
 { clear - Age. unfold lin3h15_base.first_date in Age. change (@lin3h15_base.irr true) with true in Age. fold k. lia. }
 split;[|exact Late].
 refine (lin3e716_iter.keep_later (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) (S C) (markerAt 2 (S C)) 0 V eq_refl Rap _ _ Fit Force _).
 - intros v i L J B. refine (lin3x08_tick.bottom_landL true k C v i K F ltac:(clear - L;lia) _ B).
   unfold lin3e259_index.markerAt. exact (Nat.le_trans _ _ _ J (Nat.Div0.div_le_mono (S C) (v+1) 2 ltac:(clear - L;lia))).
 - unfold lin3e259_index.markerAt. pose proof (Nat.Div0.mul_div_le (S C+1) 2) as X. clear - X. lia.
 - intros Q j L J. pose proof (Nat.Div0.mul_div_le (S C) 2) as X.
   rewrite lin3h70_root.bottom_priceL by (clear - K;lia).
   exact (proj2 (@lin3h15_e504_class.marker_class true k (S Q) j ltac:(clear - K;lia) ltac:(clear - X J L;lia)) ltac:(clear - X J L Age;lia)).
Qed.
End lin3x08_ready.

Module lin3x10_root.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e35_kap lin3e9_unit lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3h15_e504_hist
 lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr lin3h15_base lin3h15_e505_step.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Notation kept := lin3e716_rear.kept.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation passGaps := lin3e594_prefix.passGaps.
Local Opaque lin3e227_relay.balanceAt.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation QLn n := (lastTurnL (level n)).
Definition overReady (n C:nat) : Prop :=
 lin3h05_origin.first_dateO true (level n)<=S C /\
 (forall t,lin3e716_iter.canKeep (low n) (seed n) (S C+t) (savedCount (low n) (seed n) (S C) (S C/2) t)) /\
 S C<QLn n.
Theorem ready_any n C : 7<=level n -> lin3h68_root.firstOverL true (level n) C -> S C<QLn n -> overReady n C.
Proof.
 intros K F Late. set (k:=level n) in *.
 destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap].
 pose proof (lin3h70_root.bottom_ageL true k C K F) as Age.
 assert (M:markerAt 2 C<=C).
 { unfold lin3e259_index.markerAt. unfold lin3h15_base.first_date in Age. change (@lin3h15_base.irr true) with true in Age.
   pose proof (Nat.Div0.mul_div_le (C+1) 2) as X. clear - X Age. lia. }
 assert (H:(lin3e227_upper.tollL (dP (lin3e257_measured.lowD k 3))<=lin3e570_row.rowPrice (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) (S C))%Z).
 { change (lin3e227_upper.tollL (dP (lin3e257_measured.lowD k 3))<=lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) (S C) (S C/2))%Z.
   replace (S C/2) with (markerAt 2 C) by (unfold lin3e259_index.markerAt;rewrite Nat.add_1_r;reflexivity).
   exact (lin3e696_rise.large_next _ _ C _ V Rap ltac:(change (50<=68317413376)%Z;lia) M (lin3x08_ready.spentL true k C K F)). }
 pose proof (proj2 (lin3e695_edge.first_iff _ _ (S C) V Rap) H) as Fit.
 pose proof (lin3e695_edge.forced_fit _ _ _ Rap Fit) as Force.
 split.
 { clear - Age. unfold lin3h15_base.first_date in Age. change (@lin3h15_base.irr true) with true in Age. fold k. lia. }
 split;[|exact Late].
 refine (lin3e716_iter.keep_later (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) (S C) (S C/2) 0 V eq_refl Rap _ _ Fit Force _).
 - intros v i L J B. refine (lin3x08_tick.bottom_landL true k C v i K F ltac:(clear - L;lia) _ B).
   unfold lin3e259_index.markerAt. exact (Nat.le_trans _ _ _ J (Nat.Div0.div_le_mono (S C) (v+1) 2 ltac:(clear - L;lia))).
 - pose proof (Nat.Div0.mul_div_le (S C) 2) as X. clear - X. lia.
 - intros Q j L J. pose proof (Nat.Div0.mul_div_le (S C) 2) as X.
   rewrite lin3h70_root.bottom_priceL by (clear - K;lia).
   exact (proj2 (@lin3h15_e504_class.marker_class true k (S Q) j ltac:(clear - K;lia) ltac:(clear - X J L;lia)) ltac:(clear - X J L Age;lia)).
Qed.
Section G.
Variables (n:nat) (C:nat) (B:list run).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d0 := (low n).
Local Notation r0 := (seed n).
Local Notation QL := (lastTurnL ka).
Local Notation m0 := (S C/2).
Hypothesis K : 7<=ka.
Hypothesis RR : overReady n C.
Definition contactAt (T:list run) (z:list lev) : Prop :=
 exists w Y,lin3e672_lean.walks up (@lin3h15_e504_hist.due true ka C) z T w Y /\ kept d0 r0 (S C) m0 Y w B.
Definition atRefusalG (FbN:N) (c:Q*tape) : Prop :=
 exists (T:list run) (post:list lev),
  freeAtT n FbN T QL post c /\ lin3e664_solid.intact d0 r0 QL (wideMarker d0 r0 (QL-1)) /\
  runsZ (dP d0) post T=trailRuns (passGaps d0 r0 QL (wideMarker d0 r0 (QL-1))) (rearAfter d0 r0 (S C) m0 (QL-S C) B).
Definition countG (mm:nat) : nat := savedCount d0 r0 (S C) m0 (mm-S C).
Lemma count_lastG : countG QL=wideMarker d0 r0 (QL-1).
Proof.
 pose proof (proj2 (proj2 RR)) as Late. unfold countG. remember (QL-S C) as j eqn:E. destruct j as [|j];[exfalso;clear - E Late;lia|].
 cbn [lin3e716_iter.savedCount]. f_equal. clear - E. lia.
Qed.
Definition onDate (FbN:N) : lin3e636_ports.visitState := fun R u z c => S C<=u /\ freeAtT n FbN R u z c.
Lemma date_split (FbN:N) : lin3e666_tail.flexible up (onDate FbN).
Proof.
 intros R j z c T w [L H] E. split;[exact L|].
 unfold lin3h07_young.freeAtT,lin3e20_zone.denZ in *. cbv zeta in *. rewrite <-E. exact H.
Qed.
Lemma date_walks (FbN:N) : lin3e674_clock.walkingVisits (dP d0) (lin3e570_row.rowIn d0 r0) QL (onDate FbN).
Proof.
 intros R j t c w T Bd [L H] Act.
 rewrite lin3h70_root.bottom_cashL in Act by (clear - K;lia).
 rewrite (@lin3h15_e525_plan.amount_at true) in Act. rewrite <-lin3h07_all.free_true in H.
 assert (FD:lin3h05_origin.first_dateO true ka<=j) by (exact (Nat.le_trans _ _ _ (proj1 RR) L)).
 destruct (lin3h92_walk.walk_budgetO true n FbN R j t c T w FD
   (lin3x03_budget.budget_beforeU n j K ltac:(clear - FD;lia) Bd) H Act) as (dst & Run & Fr).
 rewrite lin3h07_all.free_true in Fr.
 exists dst. split;[exact Run|]. split;[clear - L;lia|exact Fr].
Qed.
Theorem over_refusal (FbN:N) (T:list run) (z:list lev) (c:Q*tape) :
 lin3h05_origin.first_dateO true ka<=C -> freeAtT n FbN T C z c -> contactAt T z ->
 exists dst,c -[tm]->+ dst /\ atRefusalG FbN dst.
Proof.
 intros FD Fr (w & Y & Act & Kp). pose proof (proj2 (proj2 RR)) as Late. pose proof (proj1 (proj2 RR)) as Keep.
 rewrite (@lin3h15_e525_plan.amount_at true) in Act. rewrite <-lin3h07_all.free_true in Fr.
 destruct (lin3h92_walk.walk_budgetO true n FbN T C z c Y w FD
   (lin3x03_budget.budget_beforeU n C K ltac:(clear - FD;lia) ltac:(clear - Late;lia)) Fr Act) as (c1 & R1 & F1).
 rewrite lin3h07_all.free_true in F1.
 destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap].
 destruct (lin3e716_iter.run_kept (onDate FbN) d0 r0 (S C) m0 Y w c1 B QL (QL-S C) (date_split FbN) (date_walks FbN) V Rap
   (lin3e695_base.root_lined ka (PeanoNat.Nat.lt_le_incl _ _ K)) Keep (conj (le_n _) F1) Kp ltac:(clear - Late;lia)) as (T' & w' & dst & Run & [_ At] & [I Wd]).
 replace (S C+(QL-S C)) with QL in At,I,Wd by (clear - Late;lia).
 fold (countG QL) in I,Wd. rewrite count_lastG in I,Wd.
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ R1 Run)|]. exists T',w'. exact (conj At (conj I Wd)).
Qed.
End G.
Definition leanAtRoot (n C:nat) : Prop :=
 let x:=lin3e573_order.valueAt (low n) (seed n) C (markerAt 2 C) in
 (AP (upperP (level n))<x<lin3e227_upper.tollL (upperP (level n)))%Z.
Lemma half_even C : C mod 2=0 -> markerAt 2 C=C/2 /\ S C/2=C/2.
Proof.
 intro E. unfold lin3e259_index.markerAt. rewrite Nat.add_1_r.
 assert (S C/2=C/2);[|split;assumption].
 pose proof (Nat.div_mod C 2 ltac:(discriminate)) as D. rewrite E in D.
 symmetry. apply (Nat.div_unique (S C) 2 (C/2) 1);[lia|]. lia.
Qed.
Theorem lean_contact n C H (T:list run) post :
 7<=level n -> 0<C -> C mod 2=0 -> lin3h68_root.firstOverL true (level n) C -> leanAtRoot n C ->
 lin3e664_solid.intact (low n) (seed n) C (markerAt 2 C) ->
 (4096<=H)%N -> (KR (upperP (level n))+lin3e227_upper.tollL (upperP (level n))+4<=Z.of_N H)%Z ->
 contactAt n C (lin3e766_turn.spareRear (low n) (lin3e573_order.valueAt (low n) (seed n) C (markerAt 2 C)) H (runsZ (Pnx (upperP (level n))) post T))
  (runsZ (Pnx (upperP (level n))) post T) [(passGaps (low n) (seed n) C (markerAt 2 C)++[H],None,None)].
Proof.
 intros K C0 E F Pr Old Min Room. destruct (half_even C E) as [E1 E2].
 unfold leanAtRoot in Pr. rewrite E1 in *. set (k:=level n) in *.
 destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap].
 pose proof (lin3h70_root.bottom_ageL true k C K F) as Age.
 pose proof (Nat.Div0.mul_div_le C 2) as X.
 pose proof (lin3x08_ready.spentL true k C K F) as Sp. cbv zeta in Sp. rewrite E1 in Sp.
 destruct (lin3e766_turn.spare_turn (low n) (seed n) C H (runsZ (Pnx (upperP k)) post T) V Rap) as (w & Y & W & Kp).
 - intros v i L J B. refine (lin3x08_tick.bottom_landL true k C v i K F L _ B).
   unfold lin3e259_index.markerAt. exact (Nat.le_trans _ _ _ J (Nat.Div0.div_le_mono C (v+1) 2 ltac:(clear - L;lia))).
 - exact (lin3e695_base.root_lined k (PeanoNat.Nat.lt_le_incl _ _ K)).
 - intros Q j L J.
   rewrite lin3h70_root.bottom_priceL by (clear - K;lia).
   exact (proj2 (@lin3h15_e504_class.marker_class true k (S Q) j ltac:(clear - K;lia) ltac:(clear - X J L;lia)) ltac:(clear - X J L Age;lia)).
 - exact Old.
 - exact Min.
 - exact Room.
 - split;[exact Sp|exact (proj2 Pr)].
 - exists w,Y. rewrite E2. fold k. split;[|exact Kp].
   rewrite <-(lin3h70_root.bottom_cashL true k C) by (clear - K;lia). exact W.
Qed.
Theorem lean_refusal n C H (FbN:N) (T:list run) post (c:Q*tape) :
 7<=level n -> C mod 2=0 -> lin3h68_root.firstOverL true (level n) C -> leanAtRoot n C -> S C<QLn n ->
 lin3h05_origin.first_dateO true (level n)<=C -> 0<C ->
 lin3e664_solid.intact (low n) (seed n) C (markerAt 2 C) ->
 (4096<=H)%N -> (KR (upperP (level n))+lin3e227_upper.tollL (upperP (level n))+4<=Z.of_N H)%Z ->
 freeAtT n FbN T C (@lin3h15_e505_step.line true (level n) C (markerAt 2 C,H,None,None) post) c ->
 exists dst,c -[tm]->+ dst /\
  atRefusalG n C (lin3e766_turn.spareRear (low n) (lin3e573_order.valueAt (low n) (seed n) C (markerAt 2 C)) H (runsZ (Pnx (upperP (level n))) post T)) FbN dst.
Proof.
 intros K E F Pr Late FD C0 Old Min Room Fr.
 refine (over_refusal n C _ K (ready_any n C K F Late) FbN (runsZ (Pnx (upperP (level n))) post T) _ c FD _
   (lean_contact n C H T post K C0 E F Pr Old Min Room)).
 refine (lin3x03_site.free_split n FbN T C _ c _ _ Fr _).
 assert (W:lin3e594_prefix.saved (low n) (seed n) C (markerAt 2 C)=@lin3h15_e504_class.writes true (level n) C (markerAt 2 C)).
 { apply lin3h90_root.bottom_writesL;[clear - K;lia|exact C0]. }
 unfold lin3e594_prefix.passGaps. rewrite W. unfold lin3h15_e505_step.line,lin3h15_e505_step.frame.
 cbn [lin3e34_tr.lvOf lin3e20_zone.runsZ]. reflexivity.
Qed.
End lin3x10_root.

Module lin3x28_full.
Import lin3e83_law Znumtheory Zpow_facts lin3e92_inv lin3e35_kap lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque balanceAt.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Section Full.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S kk)).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Definition frontFull : lin3f27_link.front := if Nat.even u2 then lin3f27_link.FV else lin3f27_link.F1.
Definition qeFull : nat := 3*PK ka+9+u2*(PK ka+3)+S dd+(if Nat.even u2 then 0 else 1).
Definition twoFull : Prop :=
 lin3e221_blocks.enables ka jj dd /\ lin3e221_blocks.enables ka (jj+2) (S dd) /\
 (75*Yq ka (jj+2) (2+S dd)<11*2^pK ka)%Z /\ (2^pK ka<=160*Yq ka (jj+2) (2+S dd))%Z.
Lemma raw_full : qeFull+lin3x03_tape.slack frontFull=3*PK ka+10+u2*(PK ka+3)+S dd.
Proof. unfold qeFull,frontFull. destruct (Nat.even u2);cbn [lin3x03_tape.slack];generalize (u2*(PK ka+3));clear;intro;lia. Qed.
Lemma full_bandO : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoFull -> lin3x28_fsite.fullBandO n true QL.
Proof.
 intros K FD (_ & _ & Lo & _). unfold lin3x28_fsite.fullBandO. cbv zeta.
 pose proof (lin3e308_test.four_valid _ _ _ (lin3v20_tail4.large_line true n QL FD) (jj+2) (S dd) ltac:(clear;lia)) as V.
 pose proof (lin3e92_inv.valOKh_exp ka ltac:(clear - K;lia) _ _ V) as E.
 destruct (lin3v04_band.deficit_Y ka (jj+2) (2+S dd) ltac:(clear - K;lia) ltac:(clear;lia) E) as (z & Z0 & U & H3 & ->).
 rewrite Z0 in Lo.
 exact (lin3v04_band.edge_full _ _ z _ (proj1 (lin3e134_tok.A_big ka ltac:(clear - K;lia))) (lin3e134_tok.u_le ka ltac:(clear - K;lia)) U H3 Lo).
Qed.
Lemma full_spec : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoFull ->
 lin3e787_stop.stopSpec ka jj dd lin3e787_stop.MergeTwo.
Proof.
 intros K FD (A & B & _ & Hi). cbv beta iota zeta delta [lin3e787_stop.stopSpec].
 split;[exact A|]. split;[exact B|]. intro M.
 pose proof (lin3e308_test.four_valid _ _ _ (lin3v20_tail4.large_line true n QL FD) (jj+2) (S dd) ltac:(clear;lia)) as V.
 pose proof (proj1 (lin3e308_gate.merge_amount ka (jj+2) (S dd) ltac:(clear - K;lia) V) M) as P.
 unfold lin3e308_gate.amount in P. clear - P Hi. lia.
Qed.
Theorem pass_fullF : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoFull ->
 lin3x07_site.passF n (wid n) frontFull qeFull.
Proof.
 intros Irr K9 FD B FbN Rr c Bs.
 assert (K:7<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & U4 & _).
 pose proof (full_spec K FD B) as Test.
 destruct (lin3x28_fsite.tail_fullO true n FbN QL Rr c FD Count Room2 Fit Test (full_bandO K FD B) Bs)
   as (g & cr & Rt & mid & Run & Pay & H & At & (Rg & Cg & Bc & Cr & Rs)).
 pose proof (proj1 (proj2 Test)) as Two.
 pose proof (proj2 (proj2 Test)) as NoPay.
 destruct (lin3x28_fser.series_fullO true n QL g FD Room2 Two NoPay Pay) as ((Ser & _ & Sm & _) & (_ & Xa & _ & _) & _).
 assert (N0:2*hh+4<=cntA (S n) true) by (clear - Room2;lia).
 assert (U2:4<=u2).
 { destruct (lin3h94_tail.turns_specO true (S n) hh N0) as (_ & L2).
   destruct (lin3h94_tail.turns_specO true (S n) (S hh) ltac:(clear - Room2;lia)) as (_ & L3).
   rewrite Lc in L2,L3. clear - L2 L3 U4. lia. }
 destruct (lin3x28_ftrail.full_exitO true n FbN hh _ (S dd) g cr Rt Rr mid Ev Lc ltac:(clear - K;lia) Xa N0 Ser
   Sm U2 Pay Rg Cg Bc Cr Rs H At) as (dst & Run2 & Md).
 exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 rewrite raw_full. unfold frontFull. revert Md. unfold lin3v04_pass.mergedR.
 destruct (Nat.even u2);intro Md;exact Md.
Qed.
End Full.
End lin3x28_full.

Module lin3x14_rootg.
Import Znumtheory Zpow_facts lin3e35_kap lin3e9_unit lin3f10_guard lin3e221_loop lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone
 lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Opaque lin3e227_relay.balanceAt.
Local Transparent lin3e675_zero.fitsRow.
Section Line.
Variables (n m L:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation C := (4*m+13).
Hypothesis K : 7<=ka.
Hypothesis Ready : lin3x08_ready.rootReady n (S C).
Hypothesis Lim : forall Q, Q<=C -> RLt ka Q.
Hypothesis Late : S C<=L.
Hypothesis Zero : (valueAt d0 r0 L 0<=APz (dP d0))%Z.
Lemma pl0 : lin3e725_tag.plainRow d0 r0. Proof.
 split;[exact (proj1 (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)))|]. split.
 - rewrite (lin3h95_root.root_size ka 3). apply Nat.mod_divide;[clear;lia|]. exists (PK ka+2). unfold Pnx. clear. lia.
 - intro x. rewrite (lin3h95_root.root_lam ka 3),(lin3h95_root.root_kap ka 3). exact (lin3e735_plain.tier_residue ka 0 (PeanoNat.Nat.lt_le_incl _ _ K) x).
Qed.
Lemma mark_c : markerAt 2 C=2*m+7.
Proof. unfold lin3e259_index.markerAt. replace (C+1) with ((2*m+7)*2) by (clear;lia). rewrite Nat.div_mul by (clear;lia). clear. lia. Qed.
Lemma mark_s : markerAt 2 (S C)=2*m+7.
Proof. unfold lin3e259_index.markerAt. rewrite <-(Nat.div_unique (S C+1) 2 (2*m+7) 1) by (clear;lia). clear. lia. Qed.
Lemma pos_all a : a<=L-S C -> 0<wideMarker d0 r0 (S C+a).
Proof.
 intro Le. destruct Ready as (_ & Keep & _). destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A].
 assert (Pq:0<wideMarker d0 r0 L) by (apply lin3i43_root.pos_wide;[clear - Late;lia|exact Zero]).
 destruct (Keep a) as (_ & _ & Fo & _).
 pose proof (proj2 (lin3e663_drift.drift d0 r0 (S C+a) 0 (L-(S C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I0.
 replace (S C+a+(L-(S C+a))) with L in I0 by (clear - Le Late;lia). clear - I0 Pq. lia.
Qed.
Theorem root_layers : lin3v13_scan.guardsV d0 r0 (S C) (markerAt 2 (S C)) (S (L-S C)).
Proof.
 destruct Ready as (_ & Keep & _). destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A].
 intros a J. cbv zeta.
 split;[exact (pos_all a ltac:(clear - J;lia))|]. split;[exact (Keep a)|]. split.
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + rewrite Nat.add_0_r,mark_s. apply lin3e725_tag.tags_before;[exact pl0|clear;lia|].
     intros j Hj. exact (lin3h98_mass.limit_under true ka C j K (Lim C (le_n _)) ltac:(rewrite mark_c;clear - Hj;lia)).
   + rewrite Nat.add_succ_r. exact (lin3e725_tag.emitted_tags d0 r0 (S C+a) pl0).
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (Keep 0) as (_ & Fit & _). cbn [lin3e716_iter.savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,lin3e664_head.pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker d0 r0 (S C)) (markerAt 2 (S C))) as [Lt|Ge];[left;exact Lt|right].
     split;[apply Nat.le_antisymm;assumption|exact Y].
   + left. left. destruct (Keep a) as (_ & _ & Fo & _).
     pose proof (proj2 (lin3e663_drift.next_bar d0 r0 (S C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (lin3e663_rate.retreat 0) with 17 in Dn. pose proof (pos_all (S a) ltac:(clear - J;lia)) as Z.
     rewrite (Nat.add_succ_r (S C) a) in Z |- *. clear - Dn Z. lia.
Qed.
Lemma root_form : lin3x03_mid.cutRow n m 2=@advance true ka (2*(2*m+4)+5) (@advance true ka (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true ka (2*m+4)))).
Proof. replace (2*(2*m+4)+5) with (S (2*((2*m+4)+2))) by (clear;lia). reflexivity. Qed.
Theorem root_slot : lin3i42_link.botOKG (dP d0) (FE,3) (lin3x03_mid.cutRow n m 2) /\ lin3x07_lend.frontV (lin3x03_mid.cutRow n m 2)=(F1,3).
Proof.
 assert (H:forall Q,Q<=2*(2*m+4)+5 -> RLt ka Q) by (intros Q HQ;apply Lim;clear - HQ;lia).
 rewrite root_form. split;[exact (lin3i43_rslot.root_slotG ka m K H)|].
 rewrite (lin3h99_nine.two_adv ka (2*((2*m+4)+2)) (2*(2*m+4)+5) ((2*m+4)+2)). reflexivity.
Qed.
End Line.
End lin3x14_rootg.

Module lin3x15_rootz.
Import Znumtheory Zpow_facts lin3e35_kap lin3e9_unit lin3f10_guard lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone
 lin3e42_fast lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Opaque lin3e227_relay.balanceAt.
Local Transparent lin3e675_zero.fitsRow.
Section Line.
Variables (n m L:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation C := (4*m+11).
Hypothesis K : 7<=ka.
Hypothesis Ready : lin3x08_ready.rootReady n (S C).
Hypothesis Lim : forall Q, Q<=C -> RLt ka Q.
Hypothesis Late : S C<=L.
Hypothesis Zero : (valueAt d0 r0 L 0<=APz (dP d0))%Z.
Lemma pl0 : lin3e725_tag.plainRow d0 r0. Proof.
 split;[exact (proj1 (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)))|]. split.
 - rewrite (lin3h95_root.root_size ka 3). apply Nat.mod_divide;[clear;lia|]. exists (PK ka+2). unfold Pnx. clear. lia.
 - intro x. rewrite (lin3h95_root.root_lam ka 3),(lin3h95_root.root_kap ka 3). exact (lin3e735_plain.tier_residue ka 0 (PeanoNat.Nat.lt_le_incl _ _ K) x).
Qed.
Lemma mark_c : markerAt 2 C=2*m+6.
Proof. unfold lin3e259_index.markerAt. replace (C+1) with ((2*m+6)*2) by (clear;lia). rewrite Nat.div_mul by (clear;lia). clear. lia. Qed.
Lemma mark_s : markerAt 2 (S C)=2*m+6.
Proof. unfold lin3e259_index.markerAt. rewrite <-(Nat.div_unique (S C+1) 2 (2*m+6) 1) by (clear;lia). clear. lia. Qed.
Lemma pos_all a : a<=L-S C -> 0<wideMarker d0 r0 (S C+a).
Proof.
 intro Le. destruct Ready as (_ & Keep & _). destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A].
 assert (Pq:0<wideMarker d0 r0 L) by (apply lin3i43_root.pos_wide;[clear - Late;lia|exact Zero]).
 destruct (Keep a) as (_ & _ & Fo & _).
 pose proof (proj2 (lin3e663_drift.drift d0 r0 (S C+a) 0 (L-(S C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I0.
 replace (S C+a+(L-(S C+a))) with L in I0 by (clear - Le Late;lia). clear - I0 Pq. lia.
Qed.
Theorem root_layers : lin3v13_scan.guardsV d0 r0 (S C) (markerAt 2 (S C)) (S (L-S C)).
Proof.
 destruct Ready as (_ & Keep & _). destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A].
 intros a J. cbv zeta.
 split;[exact (pos_all a ltac:(clear - J;lia))|]. split;[exact (Keep a)|]. split.
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + rewrite Nat.add_0_r,mark_s. apply lin3e725_tag.tags_before;[exact pl0|clear;lia|].
     intros j Hj. exact (lin3h98_mass.limit_under true ka C j K (Lim C (le_n _)) ltac:(rewrite mark_c;clear - Hj;lia)).
   + rewrite Nat.add_succ_r. exact (lin3e725_tag.emitted_tags d0 r0 (S C+a) pl0).
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (Keep 0) as (_ & Fit & _). cbn [lin3e716_iter.savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,lin3e664_head.pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker d0 r0 (S C)) (markerAt 2 (S C))) as [Lt|Ge];[left;exact Lt|right].
     split;[apply Nat.le_antisymm;assumption|exact Y].
   + left. left. destruct (Keep a) as (_ & _ & Fo & _).
     pose proof (proj2 (lin3e663_drift.next_bar d0 r0 (S C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (lin3e663_rate.retreat 0) with 17 in Dn. pose proof (pos_all (S a) ltac:(clear - J;lia)) as Z.
     rewrite (Nat.add_succ_r (S C) a) in Z |- *. clear - Dn Z. lia.
Qed.
Theorem root_slot : lin3i42_link.botOKG (dP d0) (FE,3) (lin3x03_mid.cutRow n m 0) /\ lin3x07_lend.frontV (lin3x03_mid.cutRow n m 0)=(FE,3).
Proof.
 assert (H:forall Q,Q<=2*(2*m+4)+3 -> RLt ka Q) by (intros Q HQ;apply Lim;clear - HQ;lia).
 split;[|reflexivity]. split;[|exact I].
 assert (R:lin3e42_fast.RegA (upperP ka)) by exact (lin3e42_fast.regA_PL ka 1 ltac:(clear - K;lia)).
 assert (D:upperP ka mod 4=0) by (replace (upperP ka) with ((PK ka+2)*4) by (unfold upperP,Pnx;clear;lia);apply Nat.Div0.mod_mul).
 assert (Ea:forall v j,2<=v -> v<=2*(2*m+4)+3 -> j=markerAt 2 v ->
   lin3e722_price.earlyPrice (upperP ka) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due true ka v) j)).
 { intros v j L1 U ->. exact (lin3h99_price.early_gen ka v K L1 (H v U)). }
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & _).
 pose proof (lin3h99_price.refund_gen ka (2*m+4) R D (Ea (2*(2*m+4)+1) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T1)
   (Ea (2*(2*m+4)+2) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T2) (Ea (2*(2*m+4)+3) (S (S (2*m+4))) ltac:(clear;lia) ltac:(clear;lia) T3)) as Zr.
 pose proof (lin3i20_kinds.rich_tagged _ _ Zr) as G. rewrite N2Z.id in G. exact G.
Qed.
End Line.
End lin3x15_rootz.

Module lin3x11_line.
Import lin3e257_measured lin3e41_tow lin3e221_loop lin3e20_zone lin3e227_relay lin3e223_place lin3e368_origin lin3e35_kap.
Local Notation qeShort := lin3x07_short.qeShort.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lin3e699_guard.lastTurn
 lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns
 lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Notation shortTurns n := (lin3h94_tail.turnsLeftO true (S n) (S (S (lin3h05_origin.pairsO true (lin3h92_meter.lastTurnL (level n)))))).
Lemma qe_short n : qeShort n=6*P0K (level n)+22+shortTurns n*(2*P0K (level n)+5)+2*lastTurnL (level n).
Proof.
 unfold lin3x07_short.qeShort,lin3e227_relay.twoExtra,lin3h05_origin.countO. change (lin3e368_origin.origin true) with 1.
 match goal with |- context[lin3h94_tail.turnsLeftO true (S n) ?h] => generalize (lin3h94_tail.turnsLeftO true (S n) h) end.
 generalize (lastTurnL (level n)). intros q u. unfold PK. replace (2*P0K (level n)+2+3) with (2*P0K (level n)+5) by lia.
 generalize (u*(2*P0K (level n)+5)) (P0K (level n)). intros. lia.
Qed.
Lemma floor_arith p f v t zz b : t+3<=f*b -> f<=v -> zz+7<=p -> 100<=p -> Z.to_nat (13+Z.of_nat zz-536870912)+(t+39+(2*(3+zz)+1))<=6*p+22+v*b+0.
Proof. intros A B C D. pose proof (Nat.mul_le_mono_r _ _ b B). lia. Qed.
Lemma low_arith p f v d t : t+3<=f*(2*p+5) -> 2*f+1<=v+4*d -> d<=p -> 2*t+d<=v*(2*p+5)+4*d*(2*p+5).
Proof. intros A B C. pose proof (Nat.mul_le_mono_r _ _ (2*p+5) B). nia. Qed.
Lemma high_arith p f v t : f*(2*p+2)<=t -> v<=2*f -> v*(2*p+5)<=2*t+6*f.
Proof. intros A B. pose proof (Nat.mul_le_mono_r _ _ (2*p+5) B). nia. Qed.
Lemma small_arith p f t : f*(2*p+2)<=t -> 100<=p -> 200*f<=t.
Proof. intros A B. nia. Qed.
End lin3x11_line.

Module lin3x31_line.
Import lin3e257_measured lin3e259_index lin3e41_tow lin3e221_loop lin3e20_zone lin3e223_place lin3e35_kap lin3e716_iter.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation qeShort := lin3x07_short.qeShort.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lin3e699_guard.lastTurn
 lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns
 lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Notation shortTurns n := (lin3h94_tail.turnsLeftO true (S n) (S (S (lin3h05_origin.pairsO true (lin3h92_meter.lastTurnL (level n)))))).
Lemma qe_near n : qeShort n<=lin3x28_full.qeFull n<=qeShort n+8.
Proof. unfold lin3x07_short.qeShort,lin3x28_full.qeFull. destruct (Nat.even _);lia. Qed.
Section Line.
Variables (n z CR qe:nat) (ws:list lin3f27_fold.rowD).
Hypothesis K : level n=z+7.
Local Notation k := (level n).
Local Notation up := (upperP (level n)).
Local Notation T := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation F := (4^(5+z)).
Local Notation u := (shortTurns n).
Local Notation QL := (lin3h92_meter.lastTurnL (level n)).
Local Notation d0k := (lin3e257_measured.lowD (level n) 3).
Local Notation r0k := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation limit := lin3e714_train.limit.
Definition sizesFull : Prop :=
 F<=u /\ u<=2*F /\ QL<=8*F /\ 2*F+1<=u+4*(S QL-CR) /\ S QL-CR<=P0K k /\ CR<S QL.
Hypothesis N : sizesFull.
Hypothesis G : rowsGrow ws+rowGrow d0k r0k CR (S QL)<=8*T.
Hypothesis E : qeShort n<=qe<=qeShort n+8.
Lemma floor_full : Z.to_nat (13+Z.of_nat z-536870912)+(T+39+(2*(3+z)+1))<=qe.
Proof.
 destruct (lin3v05_band.top_facts k z K) as (Fp & Hx & _ & L2 & Hz & _). cbv zeta in Fp,Hx,L2,Hz.
 pose proof E as E'. rewrite lin3x11_line.qe_short in E'. pose proof (lin3x11_line.floor_arith _ _ _ _ _ _ L2 (proj1 N) Hz ltac:(lia)) as A. revert A E'.
 generalize (u*(2*P0K k+5)) QL qe. intros. lia.
Qed.
Lemma low_full : 2*T+(2*(3+z)+1)<=qe+(S QL-CR)*(up+3).
Proof.
 destruct N as (_ & _ & _ & H & D & _). destruct (lin3v05_band.top_facts k z K) as (_ & _ & _ & L2 & Hz & _). cbv zeta in L2,Hz.
 pose proof E as E'. rewrite lin3x11_line.qe_short in E'. pose proof (lin3x11_line.low_arith _ _ _ _ _ L2 H D) as A.
 assert (X:(S QL-CR)*(up+3)+(S QL-CR)=4*(S QL-CR)*(2*P0K k+5)).
 { replace up with (4*(2*P0K k+2)+8) by reflexivity. ring. }
 revert A X Hz E'. generalize ((S QL-CR)*(up+3)) (4*(S QL-CR)*(2*P0K k+5)) (u*(2*P0K k+5)) QL (S QL-CR) qe. intros. lia.
Qed.
Lemma high_full : qe+(rowsGrow ws+rowGrow d0k r0k CR (S QL))<=16*T /\ qe+(rowsGrow ws+rowGrow d0k r0k CR (S QL))+16<=limit up.
Proof.
 destruct N as (_ & H & Q & _). destruct (lin3v05_band.top_facts k z K) as (Fp & Hx & L1 & _ & Hz & F1 & _). cbv zeta in Fp,Hx,L1,Hz,F1.
 pose proof (lin3w03_size.limit_up k z K) as Lu.
 pose proof (lin3x11_line.high_arith _ _ _ _ L1 H) as A. pose proof (lin3x11_line.small_arith _ _ _ L1 ltac:(lia)) as B.
 pose proof E as E'. rewrite lin3x11_line.qe_short in E'. revert Hx F1 Lu A B Q G Fp E'.
 generalize (u*(2*P0K k+5)) QL (limit up) T F (P0K k) (rowsGrow ws+rowGrow d0k r0k CR (S QL)) qe. intros. split;lia.
Qed.
End Line.
Definition emptyFront (t0:nat) : lin3f27_link.front := if t0=?0 then FV else F1.
End lin3x31_line.

Module lin3x32_one.
Import lin3e83_law Znumtheory Zpow_facts lin3e35_kap lin3e36_res lin3e221_loop lin3e227_relay lin3h05_origin.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque balanceAt.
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
 destruct (lin3v20_room.stop_room n Irr K) as (Ev & Lc & Count & _ & Fit & _ & U4 & _).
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
 intros K Irr A. destruct (lin3v20_room.stop_room n Irr K) as (_ & Lc & _ & Rm & _).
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
Theorem size_two n : 9<=level n -> level n mod 4=1 -> lin3x03_ltwo.qeTwo n=lin3x07_short.qeShort n.
Proof.
 intros K Irr. pose proof (turns_step n 1 K Irr ltac:(lia)) as E. cbn [Nat.add Nat.sub] in E.
 unfold lin3x03_ltwo.qeTwo,lin3x07_short.qeShort. rewrite E. clear E. ring.
Qed.
End lin3x32_one.

Module lin3x14_root.
Import lin3e9_unit lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e39_inst lin3e83_law lin3e223_place lin3e257_measured lin3e305_room
 lin3e309_factors lin3e547_product lin3e555_order lin3e573_order lin3e697_power lin3h15_e504_hist lin3h68_root.
Local Open Scope Z_scope.
Local Notation dueL := (@lin3h15_e504_hist.due true).
Local Notation valueAt := lin3e573_order.valueAt.
Local Opaque lin3e671_law.rootDate Z.pow startMass limitMass.
Lemma ap_arith vA kap X t v : 10*vA>=79*X -> 0<=kap -> X=1048576*t -> v<=((lam2-1)*8283750)*t -> 0<=t -> v<=(lam2-1)*vA+kap.
Proof.
 intros A Kp EX H T. assert (L:0<=lam2-1) by (unfold lam2;lia).
 assert (B:(lam2-1)*(8283750*t)<=(lam2-1)*vA) by (apply Z.mul_le_mono_nonneg_l;[exact L|lia]).
 rewrite Z.mul_assoc in B. lia.
Qed.
Lemma close_sharp k v : (6<=k)%nat -> v<=((lam2-1)*8283750)*(lin3h98_mass.unit0 k*base_power k) -> v<=vL lam2 (kap2K k) (APz (upperP k)).
Proof.
 intros K6 H.
 pose proof (lin3e38_lvl.regPL k 1 ltac:(clear - K6;lia)) as Reg. change (lin3e38_sz.RegSz (upperP k)) in Reg.
 pose proof (lin3h78_wide.ap_form _ Reg) as Af. pose proof (proj1 Reg) as T5.
 pose proof (lin3e38_lvk.p4_lin (upperP k) ltac:(clear - T5;lia)) as Pl.
 pose proof (kap_all k 0 ltac:(clear - K6;lia)) as Kp. change (0<=kap2K k) in Kp.
 pose proof (lin3h98_mass.root_unit k) as EX. change (root_power k) with (4^Z.of_nat (upperP k)) in EX.
 assert (T0:0<=lin3h98_mass.unit0 k*base_power k).
 { apply Z.mul_nonneg_nonneg;[exact (lin3h98_mass.unit0_nonneg k)|unfold base_power;apply Z.pow_nonneg;clear;lia]. }
 unfold vL. refine (ap_arith _ _ (4^Z.of_nat (upperP k)) _ v _ Kp EX H T0).
 clear - Af Pl T5. revert Af Pl. generalize (APz (upperP k)) (4^Z.of_nat (upperP k)). intros. lia.
Qed.
Theorem zero_sharp k (u:nat) : (7<=k)%nat -> 2^9<=base_power k ->
 lam2^Z.of_nat u*lin3h98_mass.seedHi k<=((lam2-1)*8283750)*16336*base_power k ->
 valueAt (lowD k 3) (dueL k 0%nat) u 0<=APz (upperP k).
Proof.
 intros K B9 Bk. assert (K6:(6<=k)%nat) by (clear - K;lia).
 apply (lin3h98_mass.vl_le (kap2K k)). rewrite (lin3h98_mass.root_mass true k u 0 K (Nat.le_0_l _)).
 assert (G:gainAt lam2 u 0=lam2^Z.of_nat u).
 { unfold gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. apply Z.mul_1_l. }
 rewrite G. clear G. apply (close_sharp k _ K6).
 pose proof (mass_scale true k K6) as ES. unfold seedFactor in ES.
 pose proof (proj2 (lin3h98_mass.start_bracket k K6 B9)) as S1.
 pose proof (lin3h98_mass.unit0_nonneg k) as PU.
 assert (PG:0<=lam2^Z.of_nat u) by (apply Z.pow_nonneg;exact lin3i43_mass.lam_pos).
 revert ES S1 Bk PU PG.
 generalize (lin3h98_mass.unit0 k) (base_power k) (startMass k) (startMassL true k) (lin3h98_mass.seedHi k) (lam2^Z.of_nat u).
 intros U w s sL khi G1 ES S1 Bk PU PG.
 exact (lin3h98_mass.below_arith G1 sL s U w khi ((lam2-1)*8283750) PG PU ES S1 Bk).
Qed.
End lin3x14_root.

Module lin3x32_band.
Import lin3e36_res lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
Local Open Scope Z_scope.
Local Opaque pK lin3e35_kap.P0K Yq lastTurnL.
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

Module lin3xy3_slot.
(* The slot after the line's root at C = 1 mod 4 for a price up to 6 X, with the steps of lin3xv5_poly. *)
Import Znumtheory Zpow_facts lin3e38_fin lin3e35_kap lin3e9_unit lin3f10_guard lin3e221_loop lin3e223_place lin3e512_turn lin3h15_e504_hist
 lin3e41_tow lin3e20_zone lin3h15_e505_step lin3h15_e505_pay lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Opaque lin3e227_relay.balanceAt.
Local Transparent lin3e675_zero.fitsRow.
Section Line.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation C := (4*m+13).
Local Notation P0 := (upperP ka).
Local Notation x0 := (valueAt d0 r0 C (markerAt 2 C)).
Hypothesis K : 7<=ka.
Hypothesis Lim : forall Q, Q<C -> RLt ka Q.
Hypothesis Low : (x0<=6*4^Z.of_nat P0)%Z.
Lemma k7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma pl0 : lin3e725_tag.plainRow d0 r0. Proof.
 split;[exact (proj1 (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ k7)))|]. split.
 - rewrite (lin3h95_root.root_size ka 3). apply Nat.mod_divide;[clear;lia|]. exists (PK ka+2). unfold Pnx. clear. lia.
 - intro x. rewrite (lin3h95_root.root_lam ka 3),(lin3h95_root.root_kap ka 3). exact (lin3e735_plain.tier_residue ka 0 (PeanoNat.Nat.lt_le_incl _ _ k7) x).
Qed.
Lemma low_four : (x0<=6*4^Z.of_nat P0)%Z. Proof. exact Low. Qed.
Lemma mark_c : markerAt 2 C=2*m+7.
Proof. unfold lin3e259_index.markerAt. replace (C+1) with ((2*m+7)*2) by (clear;lia). rewrite Nat.div_mul by (clear;lia). clear. lia. Qed.
Lemma early_at (v j:nat) : 2<=v -> v<C -> j=markerAt 2 v ->
 lin3e722_price.earlyPrice P0 (lin3e257_gate.outR d0 (@due true ka v) j).
Proof. intros L U ->. exact (lin3h99_price.early_gen ka v k7 L (Lim v U)). Qed.
Lemma wide_contact : lin3xv5_poly.widePriceV P0 (lin3e257_gate.outR d0 (@due true ka C) (2*m+7)).
Proof.
 assert (E:lin3e257_gate.outR d0 (@due true ka C) (2*m+7)=x0).
 { rewrite mark_c,(lin3h70_root.bottom_priceL true ka C (2*m+7) ltac:(clear - K;lia)). symmetry. exact (@lin3h15_e505_pay.mark_out true ka C (2*m+7) ltac:(clear - K;lia)). }
 rewrite E. destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ k7)) as (Vi & _).
 split;[|split;[exact low_four|]].
 - rewrite mark_c. pose proof (lin3e669_align.floor_value _ _ C (2*m+7) Vi ltac:(clear;lia)) as H.
   change (lin3e38_fin.lo2K ka<=valueAt d0 r0 C (2*m+7))%Z in H. unfold lin3e38_fin.lo2K in H. revert H. generalize (valueAt d0 r0 C (2*m+7)). clear. intros. lia.
 - apply lin3e725_tag.plain_digit;[exact pl0|rewrite mark_c;clear;lia].
Qed.
Lemma root_form : lin3x03_mid.cutRow n m 2=@advance true ka C (@advance true ka (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true ka (2*m+4)))).
Proof. replace C with (S (2*((2*m+4)+2))) by (clear;lia). reflexivity. Qed.
Theorem line_slot : lin3i42_link.botOKG (dP d0) (FE,3) (lin3x03_mid.cutRow n m 2) /\ lin3x07_lend.frontV (lin3x03_mid.cutRow n m 2)=(F1,3).
Proof.
 rewrite root_form,(lin3h99_nine.two_adv ka (2*((2*m+4)+2)) C ((2*m+4)+2)). replace (S (2*m+4+2)) with (2*m+7) by (clear;lia).
 split;[|reflexivity].
 pose proof (lin3i43_rslot.reg_rootG ka k7) as Rg. pose proof (lin3i43_rslot.four_rootG ka) as F4.
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & T4 & _).
 pose proof (lin3h99_price.refund_gen ka (2*m+4) Rg F4
   (early_at (2*(2*m+4)+1) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T1)
   (early_at (2*(2*m+4)+2) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T2)
   (early_at (2*(2*m+4)+3) (S (S (2*m+4))) ltac:(clear;lia) ltac:(clear;lia) T3)) as Zr.
 pose proof (early_at (2*(2*m+4+2)) (2*m+4+2) ltac:(clear;lia) ltac:(clear;lia) T4) as A0.
 pose proof (lin3xv5_poly.wide_savedV P0 _ _ _ Rg F4 A0 wide_contact (lin3x93_wide.rich_richW _ _ Zr)) as S0. cbv zeta in S0. rewrite N2Z.id in S0.
 split;[reflexivity|]. split;[exact F4|]. split;[exact (lin3xv5_poly.wide_middleV P0 _ Rg F4 wide_contact)|].
 split;[exact (proj1 S0)|]. split;[exact (proj1 (proj2 Rg))|exact (proj2 S0)].
Qed.
End Line.
End lin3xy3_slot.

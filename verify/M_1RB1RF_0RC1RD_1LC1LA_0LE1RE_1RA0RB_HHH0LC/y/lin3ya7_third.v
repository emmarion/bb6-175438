(* lin3ya7_third, by hand (stage lin3ya7): THE LOW ROOT OF CUT REMAINDER 3 AFTER ANY LINE STOP.  Its cut spends the call row, so its rows are bumped (lin3xf3); the exit does not see that.
   exit_stopV: a lineExit is a lineStopV at every root; third_step: the step; core_third: the interface coreGives of lin3ya7_rest, so pass, lift and full rests follow as for the other roots.
   Tables: tabLow (rows of lin3xf3_olevel) and tabCross (lin3xf3_level), asked to their own end date.  No level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require lin3e9_unit lin3e227_upper lin3e257_measured lin3e259_index lin3e573_order lin3e570_row lin3e584_row lin3e714_train lin3e716_iter lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h15_e505_pay lin3h17_e546_gate lin3h22_values lin3h92_meter lin3h94_tail lin3e41_fin lin3i38_root lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i48_shape lin3i49_form lin3ex6_open lin3ex6_mid lin3v05_end lin3v19_floor lin3v20_mid lin3v23_chain lin3v23_low lin3w03_size lin3x21_open lin3x03_mid lin3xs6_z_x07_site lin3xs6_z_x07_lend lin3x08_ready lin3xb7_link lin3xs6_z_xb7_link lin3xs6_z_xb7_lend lin3xf3_root lin3xf3_mid lin3xf3_guard lin3xs6_z_xf3_guard lin3xs6_z_xf3_lstep lin3ya0_z_xf3_lstep lin3ya0_z_xf3_olstep lin3xs6_z_x14_line lin3x32_frame lin3i22_rear lin3ya0_width lin3e565_seed lin3e83_law lin3i43_rows lin3x12_line lin3h68_price lin3xf3_olevel lin3xf3_ofree lin3xs6_z_xf3_ofree lin3xf3_level lin3ya0_z_xf3_level lin3xf3_olevel lin3ya0_z_xf3_olevel lin3xf3_orbit lin3xf3_free lin3xs6_z_xf3_free lin3ya0_z_xf3_num lin3xf3_num lin3xs6_z_x14_guard lin3ex6u_y01h_rows lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3w48_c_y01g_num lin3ya0_z_w48_c_x12_line lin3ya0_z_w48_c_y01g_fast lin3ya0_z_w48_c_x40_num lin3xg2_dates lin3ya0_z_ex6u_base.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e35_kap lin3e221_loop lin3e223_place lin3y01h_cap lin3ex6u_base lin3xg2_level lin3ya0_free lin3ya3_line lin3ya3_lstop lin3ya7_exit lin3ya7_step lin3ya7_rest.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation FV := lin3f27_link.FV.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation bump := lin3i38_root.bump.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation QLn n := (lastTurnL (level n)).
Theorem exit_stopV n CR v mm fr qe : lin3x08_ready.rootReady n CR -> 2*(8*level n+64)<=CR -> lineExit n mm fr qe ->
 lin3xs6_z_x07_site.lineStopV n CR v (fun FbN=>lin3e395_band.initial_width (S n) FbN) mm fr qe.
Proof. intros Rd Big Ex (Pos & Pf & Q64 & Lim) FbN ws X c Ref. exact (Ex CR (markerAt 2 CR) _ Rd Big Pos Pf Q64 Lim FbN c Ref). Qed.
(* INTERFACE, row side for this root *)
Definition rowsBumped (N m CR QE:nat) : Prop := exists lc lt qs hc P g ws all,
 (lin3ex6_mid.midOrbitR N m 80 lc lt qs hc P g ws \/ lin3xf3_mid.midOrbitX N m 80 lc lt qs hc P g ws) /\
 lin3xf3_root.visitedOnce (Pnx (upn N)) (lin3e570_row.rowIn (lin3e41_fin.d3K (level N) 0 0 0) (@lin3h22_values.amountAt true (level N) 0) (S m)) (bump ws) /\
 (forall wz,lin3v20_mid.midRows lt qs (bump ws) wz -> wz=all) /\ length all=N /\
 rowsGrow all+rowGrow (d0 N) (r0 N) CR (S QE)<=8*dP (lin3e584_row.profile (level N) (N-2)) /\
 (forall lo hi,Z.to_nat (10+Z.of_nat (length all)-536870912)+(lin3f27_fold.liftP (length all) (Pnx (upn N))+39)<=lo -> hi+rowsGrow all+4<=limit (Pnx (upn N)) ->
  lin3xs6_z_xb7_link.linkOK 10 (Pnx (upn N)) (FE,3) (F1,3) lo hi all).
Definition lowThird (N m:nat) : Prop := lin3xf3_root.thirdRootAt N m /\
 (0<=@lin3h15_e505_pay.exitPay true (level N) (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2))) /\ 2*@lin3h15_e505_pay.exitPay true (level N) (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2)))<=11*4^Z.of_nat (upn N))%Z.
Theorem third_rest z m L fr qe all lc lt qs hc P g ws (src dst0:Q*tape) : let N:=S (S (S (S z))) in let C:=lin3x03_mid.cutDate m 3 in
 1<=z -> 9<=level N -> level N mod 4=1 -> lin3ex6_open.openReady (level N) -> level N<=16*m+43 -> 2*(8*level N+64)<=C -> S C<=L -> (valueAt (d0 N) (r0 N) L 0<=lin3e9_unit.AP (upn N))%Z ->
 lowThird N m -> (forall Q,Q<C -> lin3h05_origin.roomAtO true N Q) -> lineExit N (S L) fr qe -> fr<>FV ->
 (lin3ex6_mid.midOrbitR N m 80 lc lt qs hc P g ws \/ lin3xf3_mid.midOrbitX N m 80 lc lt qs hc P g ws) ->
 lin3xf3_root.visitedOnce (Pnx (upn N)) (lin3e570_row.rowIn (lin3e41_fin.d3K (level N) 0 0 0) (@lin3h22_values.amountAt true (level N) 0) (S m)) (bump ws) ->
 (forall wz,lin3v20_mid.midRows lt qs (bump ws) wz -> wz=all) -> length all=N -> winOK N (S z) (S C) (S L) qe (rowsGrow all+rowGrow (d0 N) (r0 N) (S C) (S L)) ->
 (forall lo hi,Z.to_nat (10+Z.of_nat (length all)-536870912)+(lin3f27_fold.liftP (length all) (Pnx (upn N))+39)<=lo -> hi+rowsGrow all+4<=limit (Pnx (upn N)) -> lin3xs6_z_xb7_link.linkOK 10 (Pnx (upn N)) (FE,3) (F1,3) lo hi all) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (S (S (S z))) z dst0 -> exists dst,src -[tm]->+ dst /\ entryF N (S (S z)) dst.
Proof.
 intros N C Z1 K9 K41 Lf HD Big Late Zero (Th & Wide) Room Ex Nf Orb Ag Sh Len Win Lk Start Run En. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand).
 assert (Ek:level (S (S (S z)))=z+7) by (unfold level;clear;lia). assert (K7:7<=level N) by (clear - K9;lia).
 assert (K4:level (S (S (S z))) mod 4=0).
 { change (level N) with (S (level (S (S (S z))))) in K41. revert K41. generalize (level (S (S (S z)))). clear. intros k H. pose proof (Nat.div_mod k 4 ltac:(discriminate)). pose proof (Nat.div_mod (S k) 4 ltac:(discriminate)). pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)). lia. }
 pose proof Th as (Lim & Over & Price & _ & LateC). change (S C<QLn N) in LateC. pose proof Price as (Odd & _ & Cap).
 pose proof (lin3x08_ready.ready_after N C K7 (conj Lim Over) Odd LateC) as Rd.
 pose proof (lin3xf3_root.third_refusal N m (bump ws) K7 HD Th Room Ag) as Rp.
 assert (Big1:2*(8*level N+64)<=S C) by (clear - Big;lia).
 pose proof (exit_stopV N (S C) (lin3xf3_root.thirdRow N m) (S L) fr qe Rd Big1 Ex) as St.
 assert (EC:2*(2*m+4+2)+3=C) by (unfold C,lin3x03_mid.cutDate;clear;lia).
 assert (Sl:lin3i42_link.botOKG (dP (d0 N)) (FE,3) (lin3xf3_root.thirdRow N m) /\ lin3xs6_z_x07_lend.frontV (lin3xf3_root.thirdRow N m)=(FE,3)).
 { apply (lin3xf3_guard.third_slot N m K7);rewrite EC;[exact Lim|exact Wide]. }
 destruct Win as (Fl & Lw & Hh & Hc). cbv zeta in Fl,Lw,Hh.
 set (T:=topT N (S z)) in *. set (gr:=rowGrow (d0 N) (r0 N) (S C) (S L)) in *.
 assert (LR:lin3xs6_z_xf3_lstep.lineRowsK N (S C) (lin3xf3_root.thirdRow N m) (S L) (S z) fr qe (lin3v20_mid.midRows lt qs (bump ws))).
 { unfold lin3xs6_z_xf3_lstep.lineRowsK. cbv zeta. intros wz Mw. rewrite (Sh wz Mw). clear wz Mw.
   assert (Len2:length all=3+S z) by (rewrite Len;reflexivity).
   assert (EZ:Z.of_nat N=(4+Z.of_nat z)%Z) by (unfold N;clear;lia). assert (EZ2:Z.of_nat (S z)=(1+Z.of_nat z)%Z) by (clear;lia).
   assert (Lo:Z.to_nat (10+Z.of_nat (length all)-536870912)+(lin3f27_fold.liftP (length all) (Pnx (upn N))+39)<=qe-(2*(3+S z)+1)).
   { rewrite Len. pose proof (lin3i48_shape.scale_top (level N) (S z)) as Sc. change (3+S z) with N in Sc. rewrite Sc,EZ. rewrite EZ2 in Fl. revert Fl. change (dP (lin3e584_row.profile (level N) (S (S z)))) with T. generalize T qe. clear. intros. lia. }
   assert (Hi:qe+gr+rowsGrow all+4<=limit (Pnx (upn N))).
   { pose proof (lin3i49_form.limit_mono (upn N) (Pnx (upn N)) ltac:(clear;unfold Pnx;generalize (upn N);intro;lia)) as Lm. revert Hc Lm. generalize qe (limit (upn N)) (limit (Pnx (upn N))) (rowsGrow all) gr. clear. intros. lia. }
   assert (Fl2:2*(3+S z)+1<=qe) by (revert Fl;generalize T;clear;intros;lia).
   pose proof (lin3w03_size.root_floor (level N) (S z)) as Rf0. change (dP (lin3e584_row.profile (level N) (S (S z)))) with T in Rf0.
   destruct (lin3xs6_z_xf3_guard.third_guard N C L _ K7 Rd Odd Cap Late Zero Big (proj1 Sl) fr (qe-(2*(3+S z)+1)+2*(3+S z)+1) qe Nf) as (Rg & Pos).
   { change (dP (d0 N)) with (upn N). revert Fl Rf0. generalize T qe (Pnx (upn N)). clear. intros. lia. }
   { change (dP (d0 N)) with (upn N). fold gr. revert Hc. generalize qe gr (rowsGrow all) (limit (upn N)). clear. intros. lia. }
   exists (qe-(2*(3+S z)+1)),qe,3,(F1,3). split;[|split;[exact Len2|split;[reflexivity|]]].
   - unfold lin3xs6_z_xb7_lend.guardsLK. rewrite Len2. split;[clear - Late;lia|]. split;[exact Nf|]. split;[clear - Fl2;lia|]. split;[exact Rg|]. split;[rewrite (proj2 Sl);exact (Lk _ _ Lo Hi)|exact Pos].
   - unfold lin3xs6_z_x07_lend.winV. rewrite Len2. intros q' (_ & W2 & W3).
     cbn [lin3f27_fold.rowsGrow] in W2. cbn [lin3i42_low.rowsLowG] in W3. change (dP (d0 N)) with (upn N) in W3. fold T.
     revert Lw Hh W2 W3. fold gr. generalize T qe ((S L-S C)*(upn N+3)) (lin3i42_low.rowsLowG all) (rowsGrow all) gr. clear. intros. lia. }
 destruct Orb as [Orb|Orb].
 - exact (lin3ya0_z_xf3_olstep.pair_step_lowRO lowa lowb (S (S z)) z hh rc cb m (S C) _ 80 (S L) fr qe lc lt qs hc P g ws src dst0 Ek K4 Z1 (Z.le_refl _) Hand (conj K9 (le_n _)) I I Lf Orb Rp St LR Start Run Out).
 - exact (lin3ya0_z_xf3_lstep.pair_step_lowRK lowa lowb (S (S z)) z hh rc cb m (S C) _ 80 (S L) fr qe lc lt qs hc P g ws src dst0 Ek K4 Z1 (Z.le_refl _) Hand (conj K9 (le_n _)) I I Lf Orb Rp St LR Start Run Out).
Qed.
(* THE TESTS *)
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition rootThird (N:nat) (r:LineLevel) : bool := match lR r with Ordinary => false | _ => if Nat.eqb (lT r) 3 then (if lin3ya0_z_w48_c_x40_num.occT (level N) (2*lM r+7)%Z then true else lin3ya0_z_xf3_num.occ3T (level N) (2*lM r+7)%Z) else false end.
Lemma third_ok N r m : 7<=level N -> Z.of_nat m=lM r -> rootThird N r=true -> startAt r m<QLn N -> startAt r m=S (lin3x03_mid.cutDate m 3) /\ lowThird N m.
Proof.
 intros K V H Lt. unfold rootThird in H.
 assert (H':lR r<>Ordinary /\ lT r=3 /\ (lin3ya0_z_w48_c_x40_num.occT (level N) (2*lM r+7)%Z=true \/ lin3ya0_z_xf3_num.occ3T (level N) (2*lM r+7)%Z=true)).
 { destruct (lR r);try discriminate H;(split;[discriminate|]);destruct (Nat.eqb (lT r) 3) eqn:E;try discriminate H;(split;[apply Nat.eqb_eq;exact E|]);destruct (lin3ya0_z_w48_c_x40_num.occT _ _);auto. }
 destruct H' as (NO & E3 & O). assert (Es:startAt r m=S (lin3x03_mid.cutDate m 3)) by (unfold startAt;rewrite E3;destruct (lR r);[congruence|reflexivity..]).
 rewrite Es in Lt. split;[exact Es|]. destruct O as [O|O].
 - exact (lin3ya0_z_xf3_olevel.lowRoot_ok N m (2*lM r+7)%Z K ltac:(clear - V;lia) O Lt).
 - exact (lin3ya0_z_xf3_num.thirdRoot_ok N m (2*lM r+7)%Z K ltac:(clear - V;lia) O Lt).
Qed.
Definition tableBumped (tab:nat->LineLevel->bool) : Prop := forall N r m CR QE,
 9<=level N<=level N -> Z.of_nat m=lM r -> lin3ex6_open.openReady (level N) -> (forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true (level N) Q) ->
 (forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true N Q) ->
 CR<S QE -> Z.of_nat CR=startZ r -> Z.of_nat QE=endZ r -> tab N r=true -> rowsBumped N m CR QE.
Theorem core_third tab : tableBumped tab -> coreGives tab rootThird.
Proof.
 intros Tab z r QE QE' fr qe (Z1 & K9 & K41 & Lf & V & HD & Big & Es & Lq & Lt & Ro & RT & Rm) N m CR Tb Lq' Ee Late Zero Ex Nf Win src dst0 Start Run En.
 assert (K7:7<=level N) by (clear - K9;unfold N;lia). destruct (third_ok N r m K7 V RT Lt) as (EC & Th).
 assert (Li:forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true (level N) Q) by (intros Q HQ;apply (proj1 (proj1 Th));unfold lin3x03_mid.cutDate;clear - HQ;lia).
 destruct (Tab N r m CR QE' (conj K9 (le_n _)) V Lf Li Rm Lq' Es Ee Tb) as (lc & lt & qs & hc & P & g & ws & all & Orb & Ag & Sh & Len & Gr & Lk).
 change (lin3x32_frame.lineEntry (S (S (S z))) (z-0) dst0) in En. rewrite Nat.sub_0_r in En.
 pose proof Th as ((Lim & Over & Price & _ & LateC) & _). pose proof Price as (Odd & _).
 pose proof (lin3x08_ready.ready_after N _ K7 (conj Lim Over) Odd LateC) as Rd.
 fold m in Big,Ro. fold N in Big,Ro. unfold CR in *. rewrite EC in *.
 refine (third_rest z m QE fr qe all lc lt qs hc P g ws src dst0 Z1 K9 K41 Lf HD _ Late Zero Th _ Ex Nf Orb Ag Sh Len (Win all _ Rd Gr) Lk Start Run En).
 - exact (proj1 (Nat.lt_succ_r _ _) Big).
 - intros Q HQ. apply Ro. clear - HQ. lia.
Qed.
Definition tabLow (N:nat) (r:LineLevel) : bool := lin3ya0_z_ex6u_base.tableT N r &&&
 lin3xf3_olevel.growO (N-2) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (startZ r) (endZ r) &&& lin3ya0_z_w48_c_y01g_fast.zeroLZ (level N) 0 (lM r+1) (lin3w48_c_y01g_num.scaleZ (level N)).
Definition tabCross (N:nat) (r:LineLevel) : bool := lin3xf3_level.lastT r &&& lin3xg2_dates.onRow lin3ya0_z_xf3_level.rowsX N r.
Theorem low_bumped : tableBumped tabLow.
Proof.
 intros N r m CR QE K V Lf Li Ro Lt Es Ee T. unfold tabLow in T. repeat rewrite lazy_and in T. destruct T as ((T & G) & U). unfold lin3ya0_z_ex6u_base.tableT in T. set (D:=datesZ (N-2) (lCut r)) in *.
 assert (KM:level N=N-2+6) by (clear - K;unfold level in *;lia). assert (K7:7<=level N) by (clear - K;lia). pose proof (quo_range (lU r)) as Qx.
 pose proof (lin3ya0_z_ex6u_base.chain_ok N _ (indexC r) m _ _ _ D _ _ V Qx T) as Ch. pose proof (lin3ya0_z_ex6u_base.nums_ok N _ (indexC r) m _ _ _ D _ _ K7 V Qx T) as Nm.
 pose proof (lin3ya0_z_ex6u_base.sizes_ok N _ (indexC r) m _ _ _ D _ _ V Qx T) as Sz. pose proof (lin3ya0_z_ex6u_base.ties_ok N _ (indexC r) m _ _ _ D _ _ V Qx T) as Ti.
 pose proof (lin3ya0_z_ex6u_base.front_ok N _ (indexC r) _ _ _ D _ _ Qx T) as Fr.
 set (h2x:=Z.to_nat (idx (lU r))) in *. set (q2:=Z.to_nat (quo (lU r))) in *. set (c:=indexC r) in *.
 assert (Un:(valueAt (lin3e41_fin.d3K (level N) 80 80 0) (@lin3h22_values.amountAt true (level N) 0) (S m) 0<=lin3e9_unit.AP (dP (lin3e41_fin.d3K (level N) 80 80 0)))%Z).
 { rewrite lin3ya0_z_w48_c_y01g_fast.zero_eq in U.
   pose proof (lin3ya0_z_w48_c_x12_line.zero_testL (level N) 0 (S m) (lM r+1)%Z _ K7 (lin3w48_c_y01g_num.scale_ok (level N)) ltac:(clear - V;lia) U) as Un. pose proof (lin3ex6u_y01h_rows.rect_twod N _ m h2x q2 c _ _ K Li Ch Nm) as (Dd & _). destruct (lin3i43_rows.coord2 (level N) 80 80 0) as (El & Ek & Ep).
   pose proof (lin3ex6u_y01h_rows.base_two N m K Li) as B. rewrite lin3e41_fin.lam3_T,(lin3e41_fin.kap3K_T (level N)) in B.
   exact (lin3x12_line.zero_line (level N) 0 _ _ _ (lin3h68_price.basePriceL true (level N)) K7 Dd El Ek Ep B (lin3x12_line.line_two (level N) K7) Un). }
 assert (Gz:lin3xf3_ofree.growthO (Z.of_nat (P0K (level N))) (N-2) (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt (HfOf D) (qfOf D) j)) (fun j=>Z.of_nat (Mf h2x (HfOf D) j))).
 { unfold lin3xf3_olevel.growO in G. apply Z.leb_le in G. unfold lin3xf3_ofree.growthO. change (Z.of_nat (P0K (level N))) with (lin3e83_law.pK (level N)). rewrite (lin3w48_c_y01g_num.scale_ok (level N)),Es,Ee,V. pose proof (lin3ya0_z_ex6u_base.dt2_z N _ c _ _ _ D _ _ Qx T) as D2. fold h2x q2 in D2. rewrite D2.
   rewrite (grow_ext (lin3w48_c_y01g_num.scaleZ (level N)) _ _ (tz D) (mz (idx (lU r)) D) (S (N-2)) 0);[exact G|].
   intros j J. split;[apply (lin3ya0_z_ex6u_base.dt_z N _ c _ _ _ D _ _ Qx T)|apply (lin3ya0_z_ex6u_base.mf_z N _ c _ _ _ D _ _ Qx T)];clear - J;lia. }
 pose proof (lin3xs6_z_xf3_ofree.rows_all N _ m h2x q2 c _ _ K KM Lf Li Ch Nm Sz Ti Un CR QE Lt Gz) as Rows.
 do 7 eexists. exists (lin3xs6_z_xf3_ofree.allRows N (N-2) m h2x q2 (HfOf D) (qfOf D)). split;[left;exact (lin3ex6u_y01h_orbit.orbit_all N _ m h2x q2 c _ _ K KM Lf Li Ro Ch Nm Sz Ti)|].
 split. { pose proof (lin3ex6u_y01h_orbit.cuts_all N _ m h2x q2 c _ _ K KM Lf Li Ch Nm Sz) as Cu.
   destruct (lin3xf3_olevel.cuts_again _ _ _ _ _ _ _ _ _ Cu) as (u & fv & ws' & Ew & _ & Ag). rewrite Ew. intro X. specialize (Ag (S m) X (le_S _ _ (le_n _))).
   assert (E1:forall v,lin3e570_row.rowIn (lin3e41_fin.d3K (level N) 0 0 0) (@lin3h22_values.amountAt true (level N) 0) v=lin3e570_row.rowIn (lin3e41_fin.d3K (level N) 80 80 0) (@lin3h22_values.amountAt true (level N) 0) v) by (intro v;unfold lin3e570_row.rowIn;cbn [lin3e41_fin.d3K dlam dkap];reflexivity).
   rewrite E1. exact Ag. }
 split;[exact (lin3xf3_ofree.shape_all N _ m h2x q2 c _ _ Ch Ti)|]. split;[rewrite lin3xf3_ofree.count_all;clear - KM;unfold level in KM;lia|].
 split;[exact (lin3xs6_z_xf3_ofree.grow_all N _ m h2x q2 c _ _ K KM Ch CR QE Lt Gz)|].
 intros lo hi Lo Hi. destruct (lin3xs6_z_x14_guard.rows_all_two _ _ 10 (Pnx (upn N)) (FE,3) lo hi (Rows FE) Lo Hi) as (Rw & Rf).
 pose proof (lin3xs6_z_xb7_link.link_rows _ _ _ _ _ _ Rw) as H. rewrite Rf,lin3xf3_ofree.last_all,Fr in H. exact H.
Qed.
Theorem cross_bumped : tableBumped tabCross.
Proof.
 intros N r m CR QE K V Lf Li Ro Lt Es Ee T. unfold tabCross,lin3xg2_dates.onRow,lin3xf3_level.lastT in T. repeat rewrite lazy_and in T. destruct T as (((T3 & Q0) & Tw) & T). set (D:=datesZ (N-2) (lCut r)) in *.
 assert (KM:level N=N-2+6) by (clear - K;unfold level in *;lia). assert (K7:7<=level N) by (clear - K;lia). pose proof (quo_range (lU r)) as Qx.
 pose proof (lin3ya0_z_xf3_level.chain_ok N _ (indexC r) m _ _ _ D _ _ V Qx T) as Ch. pose proof (lin3ya0_z_xf3_level.nums_ok N _ (indexC r) m _ _ _ D _ _ K7 V Qx T) as Nm.
 pose proof (lin3ya0_z_xf3_level.sizes_ok N _ (indexC r) m _ _ _ D _ _ V Qx T) as Sz. pose proof (lin3ya0_z_xf3_level.ties_ok N _ (indexC r) m _ _ _ D _ _ V Qx T) as Ti.
 pose proof (lin3ya0_z_xf3_level.growth_ok N _ (indexC r) m _ _ _ D _ _ V Qx T CR QE Es Ee) as Gz. pose proof (lin3ya0_z_xf3_level.hx_z N _ (indexC r) _ _ _ D _ _ Qx T) as Hx.
 set (h2x:=Z.to_nat (idx (lU r))) in *. set (q2:=Z.to_nat (quo (lU r))) in *. set (c:=indexC r) in *.
 assert (Qz:q2=0) by (apply Z.eqb_eq in Q0;unfold q2;rewrite Q0;reflexivity).
 assert (Tl:S (lin3e565_seed.thirdDate h2x)<m) by (apply Z.ltb_lt in Tw;unfold lin3e565_seed.thirdDate;clear - Tw Hx V;lia).
 do 7 eexists. exists (lin3xs6_z_xf3_free.allX N (N-2) m h2x (HfOf D) (qfOf D)). split;[right;exact (lin3xf3_orbit.orbit_all N _ m h2x q2 c _ _ K KM Lf Li Ro Ch Nm Sz Ti Qz Tl)|].
 split;[exact (lin3xf3_orbit.again_all N _ m h2x q2 c _ _ K Li Ch Nm Sz Qz Tl (S m) (le_S _ _ (le_n _)))|]. split;[exact (lin3xf3_free.shape_all N _ m h2x q2 c _ _ Ch Ti)|].
 split;[rewrite lin3xf3_free.count_all;clear - KM;unfold level in KM;lia|]. split;[exact (lin3xs6_z_xf3_free.grow_all N _ m h2x q2 c _ _ K KM Ch Qz Tl CR QE Lt Gz)|].
 intros lo hi Lo Hi. pose proof (lin3xs6_z_xf3_free.link_all N _ m h2x q2 c _ _ K KM Lf Li Ch Nm Sz Ti Qz Tl CR QE Lt Gz) as Lk. pose proof (lin3ya0_z_xf3_level.front_ok N _ c _ _ _ D _ _ Qx T) as Fr. rewrite <-Fr. exact (Lk FE lo hi ltac:(discriminate) Lo Hi).
Qed.
Definition coreL : coreGives tabLow rootThird := core_third _ low_bumped.
Definition coreX : coreGives tabCross rootThird := core_third _ cross_bumped.
End WidthS.

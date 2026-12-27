(* 23 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e707_train e110_to_h08_path e17_to_f74_low e184_to_e227_upper e185_to_e650_third e202_to_i05_turn
 e20_to_ex5_tie e224_to_e483_uniform e227_to_e335_child e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range
 e259_to_i38_budget e267_to_e581_range e272_to_h69_last e27_to_e38_up e290_to_e549_weight e305_to_e311_small e308_factor_to_test e30_to_e40_chk
 e318_to_e675_turn e33_to_e115_p10 e343_to_e695_law e38_to_e579_speed e38_to_e772_index e395_to_e761_measure e39_to_w08_pow e409_to_h50_bridge
 e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e565_to_exv_law
 e570_to_e617_path e644_to_e648_wide e645_to_x17_dig e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear
 e679_to_e695_base e697_to_h22_four e714_to_x04_gap e725_space_to_space e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall
 e742_to_v05_band e756_to_i22_rear e774_to_xf2_cut e774_to_xu8_good e786_to_v10_fold e83_to_e89_tokj ex1_to_ya1_cond ex6_to_h24_blank
 ex6u_to_i31_tower ex6u_to_xb1_scan ex6u_to_xt1_lroot ex6u_to_xt1_lscan ex6u_to_xw8_marg ex6u_to_xy2_mid exd_to_xx0_root exv_to_exv_rows
 exv_to_xy0_read exv_to_yb1_paid f11_to_f80_f12_child f14_to_v04_gain f17_to_h93_rows f29_to_v23_size f56_to_xe5_cut h09_to_h50_depth
 h17_to_h17_e595_range h18_to_h32_touch h20_to_h30_restart h32_to_x21_row h68_to_x12_v_i40_rows h92_to_x75_band h94_to_x28_fser i02_to_v14_face
 i03_to_zf0_contact i04_to_v06_grow i12_to_w12_guards i32_to_i35_ten i42_to_xy3_slot v18_to_xf4_cut v20_to_xm9_room v20_to_xt6_lnum
 v21_cthree_to_cthree w27_to_xt0_tall w41_to_xt7_root x07_to_x29_debris x12_to_yb7_date x28_to_ya7_exit xf3_to_yb1_edge1 xj2_to_xu6_route
 xm9_to_ya0_z_xm9_pass xs7_to_xw4_visit xv4_to_ya4_high0.
From L3 Require lin3ya7_roots.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.

Module lin3x06_step.
Import lin3e221_loop.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP
 lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns
 lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Lemma open_next n0 : level (S n0) mod 4=0 -> lin3ex6_open.openReady (level (S (S n0))) -> lin3ex6u_c_x06_base.openLevel (level (S (S n0))).
Proof.
 intros H B. apply lin3x06_line.open_mod;[exact B|]. replace (level (S (S n0))) with (S (level (S n0))) by (unfold level;lia).
 pose proof (Nat.div_mod_eq (level (S n0)) 4) as D. rewrite H in D.
 replace (S (level (S n0))) with (1+(level (S n0)/4)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity.
Qed.
End lin3x06_step.

Module lin3xe1_wire.
(* CrossFour on the line through the pass route, over any root that route knows (ordinary, lean, empty). The four-turn stop is a pass that does not
   depend on the root; its size is the short one plus 1 (size_four). The level is a variable everywhere; the first argument of lineT / lineX is level -
   4. *)
Import Individual62 lin3r_rules lin3e221_loop lin3ex6u_base.
Local Open Scope bool_scope. Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Lemma turns_step3 n : 9<=level n -> level n mod 4=1 ->
 let kk:=lin3h05_origin.pairsO true (lastTurnL (level n)) in
 lin3h94_tail.turnsLeftO true (S n) (S (S kk))=S (lin3h94_tail.turnsLeftO true (S n) (S (S (S kk)))).
Proof.
 intros K Irr kk. destruct (lin3v20_room.stop_room n Irr K) as (_ & Lc & _ & Rm & _). fold kk in Rm. revert Rm. generalize kk. clear kk. intros h Rm.
 destruct (lin3h94_tail.turns_specO true (S n) (S (S h)) ltac:(lia)) as (_ & E1).
 destruct (lin3h94_tail.turns_specO true (S n) (S (S (S h))) ltac:(lia)) as (_ & E2).
 rewrite Lc in E1,E2. lia.
Qed.
Theorem size_four n : 9<=level n -> level n mod 4=1 -> lin3v20_lfour.qeFour n=S (lin3x07_short.qeShort n).
Proof.
 intros K Irr. pose proof (turns_step3 n K Irr) as E. cbv zeta in E.
 unfold lin3v20_lfour.qeFour,lin3x07_short.qeShort,lin3v20_lfour.fourT,lin3v20_lfour.fourH. rewrite E. clear E. ring.
Qed.
End lin3xe1_wire.

Module lin3xf3_guard.
Import Znumtheory Zpow_facts lin3e35_kap lin3e9_unit lin3f10_guard lin3e221_loop lin3e93_sweep lin3e223_place lin3e512_turn lin3h15_e504_hist
 lin3e41_tow lin3e20_zone lin3e34_tr lin3e41_fin lin3e288_reserve lin3e42_fast lin3e525_tick lin3h15_e505_pay lin3h17_e512_turn lin3h17_e546_gate
 lin3h36_four lin3h51_adm lin3h40_route.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Transparent lin3e675_zero.fitsRow.
Section Line.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Hypothesis K : 7<=ka.
Lemma pl0 : lin3e725_tag.plainRow d0 r0. Proof.
 split;[exact (proj1 (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)))|]. split.
 - rewrite (lin3h95_root.root_size ka 3). apply Nat.mod_divide;[clear;lia|]. exists (PK ka+2). unfold Pnx. clear. lia.
 - intro x. rewrite (lin3h95_root.root_lam ka 3),(lin3h95_root.root_kap ka 3). exact (lin3e735_plain.tier_residue ka 0 (PeanoNat.Nat.lt_le_incl _ _ K) x).
Qed.
End Line.
End lin3xf3_guard.

Module lin3xg2_rows.
(* The rectangles of all rows from the numbers, and what the numbers of one cut row give. The cut numbers are asked for each row. *)
Import Znumtheory Zpow_facts lin3e9_unit lin3e221_loop lin3e41_tow lin3h30_ladder lin3e549_gate lin3e39_inst lin3e302_pure lin3e27_geo
 lin3h17_e546_gate lin3h22_values lin3e227_upper lin3e41_fin.
Local Open Scope nat_scope.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Import lin3e38_lvl lin3h32_line lin3h32_rows lin3h36_four lin3i27_grow lin3i27_rect lin3i31_tower lin3i40_rows lin3i40_toll.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Notation BL k := (lin3h68_price.basePriceL true k).
(* the chain every kind satisfies: row two under its deadline, every row above at most at its deadline *)
Import lin3ex6u_y01h_rows.
Local Notation PL := lin3e38_lvl.PL.
Local Notation massR := lin3w11_mass.massR.
Local Opaque lin3h22_values.amountAt Z.pow lin3e83_law.pK.
Definition rowChainG (M m h2x q2 c:nat) (Hf qf:nat->nat) : Prop :=
 (dt2 h2x q2<m)%nat /\ (forall j,(j<=M)%nat -> (dt Hf qf j<=Mf h2x Hf j)%nat) /\ (c<M)%nat.
Section Rows.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation ds := (dscG (level n)).
Hypothesis K : (9<=ka)%nat.
Hypothesis Lim : forall Q,(Q<=4*m+11)%nat -> @lin3h17_e546_gate.rootLimit true ka Q.
Lemma K7 : (7<=ka)%nat. Proof. clear - K. lia. Qed.
(* Row three's rectangle is a premise of everything above it. *)

Lemma coords j : dlam (ds j)=lamT (S (S j)) /\ dkap (ds j)=kapT ka (S (S j)) /\ dP (ds j)=PL ka (S (S (S j))).
Proof. destruct j as [|i];[exact (lin3i43_rows.coordS0 ka)|exact (lin3i43_rows.coordSS ka i)]. Qed.
Lemma row_mass j : 16336*rowW ka j=massR ka (S j).
Proof. destruct j as [|i];[exact (lin3x12_line.line_three ka K7)|exact (lin3x12_line.line_mass ka i K7)]. Qed.
Lemma base_two : vL lam3 (kap3K ka) (am ka 0)=BL ka.
Proof.
 rewrite (lin3h70_link.amount_price true ka 0 K7).
 - change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. apply Z.mul_1_l.
 - apply Lim. unfold lin3e549_bounds.callDate. clear. lia.
Qed.
End Rows.
End lin3xg2_rows.

Module lin3xg2_orbit.
Import Znumtheory Zpow_facts lin3e27_geo lin3e9_inv lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3e41_tow lin3e20_zone lin3e34_tr
 lin3e41_fin lin3e288_reserve lin3e525_tick lin3h17_e546_gate lin3h22_values lin3h36_four lin3h51_adm lin3h40_route lin3ex6u_y01h_orbit.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation callG := lin3i36_line.callG.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation linedUp := lin3e695_drop.linedUp.
Local Notation compatible := lin3e579_class.compatible.
Local Notation rapid := lin3e318_three.rapid.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation profile := lin3e584_row.profile.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Section Orbit.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat).
Local Notation ka := (level n).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation ten := (lin3i37_inst.rowsTen n d2 ds).
Local Notation qsj := (qsL qf).
Hypothesis K : 9<=ka.
Hypothesis EM : ka=M+6.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Ch : lin3xg2_rows.rowChainG M m h2x q2 c Hf qf.
Hypothesis Ti : rowTies M c Hf qf.
(* Facts about the rows that the orbit reads. *)

Lemma k7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma cM : c<M. Proof. exact (proj2 (proj2 Ch)). Qed.
Lemma row_profile k z : dscG k (S z)=profile k z.
Proof.
 destruct z as [|z];[|reflexivity]. rewrite lin3e584_row.profile_zero. reflexivity.
Qed.
Lemma facts_row j : j<=M -> dlam (ds j)=lamT (S (S j)) /\ rapid (ds j) /\ linedUp (ds j) /\ compatible (ds j) /\ dh (ds j)<=4*ka+20.
Proof.
 intro H. assert (K3:3<=ka) by (clear - K;lia). pose proof k7 as K7.
 split;[exact (proj1 (lin3xg2_rows.coords n j))|].
 destruct j as [|z].
 - split;[exact (lin3h78_wide.rapid_e4 ka 0 K3)|].
   split;[exact (lin3h85_turn.lined_e4 ka 0 K7)|].
   split;[exact (lin3h85_turn.compatible_e4 ka 0 K3)|]. change (dh (ds 0)) with (ka+9). clear - K. lia.
 - rewrite (row_profile ka z). assert (Zk:z<=ka) by (clear - H EM;lia).
   destruct (lin3e658_general.broad_profile ka z (PeanoNat.Nat.lt_le_incl _ _ K7) Zk) as (_ & Ra & _).
   split;[exact Ra|]. split;[exact (lin3e695_line.profiles_lined ka z (PeanoNat.Nat.lt_le_incl _ _ K7) Zk)|].
   split;[exact (proj2 (proj2 (lin3e648_wide.profiles ka z (PeanoNat.Nat.lt_le_incl _ _ K7) Zk)))|].
   change (dh (profile ka z)) with (lin3e270_range.span ka (lin3e584_row.rowIndex z)).
   unfold lin3e270_range.span,lin3e584_row.rowIndex. clear - K Zk. lia.
Qed.
Lemma size j : j<=195+ka -> Pnx (dP (ds j))=dP (ds (S j)).
Proof. intro H. exact (eq_sym (proj1 (lin3i35_ten.dsc_chain ka j K H))). Qed.
Lemma link j i : j<=195+ka -> childClock (ds j) (bT j) i=rowIn (ds (S j)) (bT (S j)) i.
Proof. intro H. symmetry. exact (lin3i35_chain.clock_link (ds j) (ds (S j)) (bT j) i (lin3i35_ten.dsc_chain ka j K H)). Qed.
Lemma chain_two : lin3e41_tow.ChD d2 (ds 0).
Proof. exact (lin3e41_fin.ch34_K ka 80 80 0 (ka+9) (S (ka+9)) 0 ltac:(clear - K;lia)). Qed.
Lemma link_two i : childClock d2 amK i=rowIn (ds 0) (bT 0) i.
Proof. symmetry. exact (lin3i35_chain.clock_link d2 (ds 0) amK i chain_two). Qed.
Lemma compatible_two : compatible d2.
Proof.
 split;[exact (lin3e579_speed.scale_even 1)|].
 split;[change (dc d2) with (lin3e40_l3.c3h ka);change (dh d2) with (ka+7);unfold lin3e40_l3.c3h,lin3e39_inst.c3K;apply Z.mod_pos_bound;apply lin3e9_inv.mZ_pos|].
 unfold lin3e573_order.capital,lin3e27_geo.vL. change (dlam d2) with (lamT 1). change (dkap d2) with (kapT ka 1).
 change (dc d2) with (lin3e40_l3.c3h ka). change (dh d2) with (ka+7).
 rewrite Z.add_comm. exact (lin3e41_fin.hres3_T ka ltac:(clear - K;lia)).
Qed.
Lemma below_two : Pnx (upperP ka)=dP d2.
Proof. exact (eq_sym (lin3h87_two.e2_next ka)). Qed.
Lemma call_all v : v<m -> callG n v=rowIn d2 amK v.
Proof.
 intro H. assert (E:ka-4=n) by (unfold level;clear;lia).
 pose proof (lin3i37_inst.call_input ka 80 80 0 v k7 (Lim (4*S (S v)+3) ltac:(clear - H;lia))) as X. rewrite E in X. exact X.
Qed.
Lemma base j : childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j) 0=bT j.
Proof. exact (eq_sym (lin3i27_grow.baseT_low n d2 ds j)). Qed.
Lemma two_size : dh d2<=4*ka+20. Proof. change (dh d2) with (ka+7). clear - K. lia. Qed.
Lemma two_rapid : rapid d2. Proof. exact (lin3e318_three.middle_rapid ka 80 80 0 ltac:(clear - K;lia)). Qed.
Lemma tie_at j : c<=j<M -> Hf j=dt Hf qf (S j). Proof. exact (proj1 Ti j). Qed.
Lemma tie_count a : forall i, i+a=M -> c<i -> 13*4^(S a)-3+lin3i37_bridge.tcnt (ten i (S a)) (qsj i (S a))=dt Hf qf i.
Proof.
 induction a as [|a IH];intros i Ei Ci.
 - assert (i=M) by (clear - Ei;lia). subst i. cbn [lin3i37_inst.rowsTen qsL lin3i37_bridge.tcnt tl hd]. unfold lin3ex6u_y01h_rows.dt,thirdDate. rewrite (proj1 (proj2 Ti)).
   change (13*4^1-3) with 49. clear. lia.
 - pose proof (IH (S i) ltac:(clear - Ei;lia) ltac:(clear - Ci;lia)) as E. rewrite <-(tie_at i ltac:(clear - Ei Ci;lia)) in E.
   change (lin3i37_bridge.tcnt (ten i (S (S a))) (qsj i (S (S a)))) with (4*lin3i37_bridge.tcnt (ten (S i) (S a)) (qsj (S i) (S a))+qf i).
   unfold lin3ex6u_y01h_rows.dt,thirdDate. rewrite (Nat.pow_succ_r' 4 (S a)). pose proof (Nat.pow_nonzero 4 (S a) ltac:(discriminate)) as N. revert E N.
   generalize (lin3i37_bridge.tcnt (ten (S i) (S a)) (qsj (S i) (S a))) (4^S a) (Hf i) (qf i). clear. intros. lia.
Qed.
Definition ltAll : rowsT := ten (S c) (M-c).
Definition qsAll : list nat := qsj (S c) (M-c).
Definition lcAll : rowsT := cutL n d2 ds 0 (S c) (M-c).
Lemma index_all : 13*4^(M-c)-3+lin3i37_bridge.tcnt ltAll qsAll=Hf c.
Proof.
 pose proof cM as CM. unfold ltAll,qsAll. replace (M-c) with (S (M-S c)) by (clear - CM;lia).
 rewrite (tie_count (M-S c) (S c) ltac:(clear - CM;lia) (Nat.lt_succ_diag_r c)). symmetry. exact (tie_at c (conj (le_n _) CM)).
Qed.
End Orbit.
End lin3xg2_orbit.

Module lin3xg2_free.
(* One row, guard side: for any front fr the row's word passes its guard and leaves the front f fr *)
Import Znumtheory Zpow_facts lin3e35_kap lin3e221_loop lin3e93_sweep lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr lin3e41_fin
 lin3e288_reserve lin3e525_tick lin3h17_e546_gate lin3h22_values lin3h36_four lin3h51_adm lin3h40_route lin3ex6u_y01h_orbit lin3xg2_orbit
 lin3ex6u_y01h_free.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation ldat := lin3e41_tow.ldat.
Local Notation freeG := lin3x12_guard.freeG.
Local Notation free2G := lin3x14_guard.free2G.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt lin3e39_inst.lamT Z.pow.
Definition rowGuard (d:ldat) (r:Z) (u m:nat) v (f:lin3f27_link.front->lin3f27_link.front) : Prop := forall mg fr,(1<=mg<=mg)%Z ->
 freeG mg d r u m v (fr,3) (f fr,3) \/ free2G mg d r u m v (fr,3) (f fr,3).
Fixpoint lastG (ff:nat->lin3f27_link.front->lin3f27_link.front) (i a:nat) (fr:lin3f27_link.front) : lin3f27_link.front :=
 match a with O => fr | S a' => lastG ff (S i) a' (ff i fr) end.
Section Free.
Variables (n M:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Hypothesis K : 9<=ka.
Hypothesis EM : ka=M+6.
(* The facts about the rows that the word above reads: a guard for every row, with the front ff j that it leaves. *)

Lemma tieC_step d r h l q qs k (X:nat) : lin3i37_bridge.tcnt l qs=k -> h+k=X ->
 lin3v20_mid.tieC ((d,r,h)::l) (q::qs)=(d,r,thirdDate X+q,thirdDate X+q,cutFields d r X q)::lin3v20_mid.tieC l qs.
Proof. intros <- <-. reflexivity. Qed.
Lemma pnx_z a b : b=Pnx a -> Z.of_nat b=(4*Z.of_nat a+8)%Z. Proof. intros ->. unfold Pnx. lia. Qed.
Lemma up_z : Z.of_nat up=(8*Z.of_nat (P0K ka)+16)%Z.
Proof. rewrite (lin3i43_size.up_eq ka). generalize (P0K ka). clear. intros. lia. Qed.
Lemma size_two : Z.of_nat (dP d2)=sizeZ (Z.of_nat (P0K ka)) 0.
Proof. rewrite (pnx_z up (dP d2) (eq_sym (below_two n))),up_z. reflexivity. Qed.
Lemma size_row j : j<=196+ka -> Z.of_nat (dP (ds j))=sizeZ (Z.of_nat (P0K ka)) (S j).
Proof.
 induction j as [|j IH];intro J.
 - rewrite (pnx_z (dP d2) _ (proj1 (chain_two n K))),size_two. reflexivity.
 - rewrite (pnx_z (dP (ds j)) _ (eq_sym (size n K j ltac:(clear - J;lia)))),(IH ltac:(clear - J;lia)). reflexivity.
Qed.
Lemma grow_cons d r u mm v ws : rowsGrow ((d,r,u,mm,v)::ws)=rowGrow d r u mm+rowsGrow ws. Proof. reflexivity. Qed.
Lemma grow_one d r u mm : u<=mm -> (Z.of_nat (rowGrow d r u mm)<=growB (Z.of_nat u) (Z.of_nat mm) (Z.of_nat (dP d)))%Z.
Proof. intro H. apply lin3w10_size.grow_int;[exact H|clear;lia|apply Z.le_refl]. Qed.
Local Notation T := (dP (lin3e584_row.profile (level n) M)).
Lemma top_row : T=dP (ds (S M)). Proof. rewrite row_profile. reflexivity. Qed.
Section Growth.
Lemma low_row j : j<=196+ka -> up<=dP (ds j).
Proof.
 induction j as [|j IH];intro J.
 - rewrite (proj1 (chain_two n K) : dP (ds 0)=Pnx (dP d2)),<-(below_two n). unfold Pnx. generalize up. clear. intros. lia.
 - specialize (IH ltac:(clear - J;lia)). rewrite <-(size n K j ltac:(clear - J;lia)). unfold Pnx. clear - IH. lia.
Qed.
Lemma high_row i : forall j, j+i=M -> Pnx (dP (ds j))<=T.
Proof.
 rewrite top_row. induction i as [|i IH];intros j E.
 - assert (j=M) by (clear - E;lia). subst j. rewrite (size n K M ltac:(clear - EM K;lia)). apply le_n.
 - specialize (IH (S j) ltac:(clear - E;lia)). rewrite (size n K j ltac:(clear - E EM K;lia)). unfold Pnx in IH. clear - IH. lia.
Qed.
End Growth.
End Free.
End lin3xg2_free.

Module lin3xg2_kind.
(* What one row of the line has to supply (kindAt): the visits it passes on to the row above, and the guard with the front it leaves. *)
Import Znumtheory Zpow_facts lin3e35_kap lin3e221_loop lin3e93_sweep lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr lin3e41_fin
 lin3e288_reserve lin3e525_tick lin3h17_e546_gate lin3h22_values lin3h36_four lin3h51_adm lin3h40_route lin3ex6u_y01h_orbit lin3xg2_orbit
 lin3ex6u_y01h_free lin3xg2_free.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt lin3e39_inst.lamT Z.pow.
Section Kinds.
Variables (n h2x c:nat) (Hf qf:nat->nat).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation Mj := (Mf h2x Hf).
Definition kindAt (j:nat) (f:lin3f27_link.front->lin3f27_link.front) : Prop :=
 (j<=c -> lin3xg2_row.rowPass (ds j) (bT j) (Hf j) (dt Hf qf j) (Mj j) (cutFields (ds j) (bT j) (Hf j) (qf j))) /\
 rowGuard (ds j) (bT j) (dt Hf qf j) (Mj j) (cutFields (ds j) (bT j) (Hf j) (qf j)) f.
End Kinds.
End lin3xg2_kind.

Module lin3ya0_z_xj2_pass.
(* A line stop CrossFour with room for the leaning rear is a pass of the line (pass_four_lean). *)
Import Znumtheory Zpow_facts lin3e37_lean lin3e221_loop lin3e227_relay lin3h05_origin lin3r_rules lin3e35_kap lin3e27_geo lin3e36_res lin3e83_law
 lin3e308_gate lin3e308_test lin3e368_origin lin3e787_stop lin3h92_meter lin3w11_tests lin3y01g_num lin3ex6u_base lin3xj2_pass.
Section WidthS.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque balanceAt.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Section Cross.
Variable n:nat.
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S (S kk))).
Local Notation tt := (S (S dd)).
Local Notation aa := (lin3h94_tail.trailIndexO ka true hh).
Theorem pass_four_lean : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> lin3e787_stop.stopSpec ka jj dd lin3e787_stop.CrossFour -> lin3xj2_room.leanRoomL n ->
 lin3x07_site.passF n (wid n) lin3f27_link.F1 (lin3v20_lfour.qeFour n).
Proof.
 intros Irr K9 FD Test Lr FbN Rr c Bs.
 assert (K:7<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & U4 & _).
 unfold lin3xj2_room.leanRoomL in Lr. change (lin3v20_lfour.fourT n) with tt in Lr. change (lin3v20_lfour.fourI n) with (lin3e36_res.i0K ka+(aa-2)) in Lr.
 pose proof (lin3xj2_ser.room_exact ka _ _ K Lr) as Ex. pose proof Ex as Guard. rewrite <-lin3f12_gap.six_gap in Guard.
 destruct (lin3xj2_tail.tail_leanO true n FbN QL Rr c FD Count Room2 Fit Test Guard Bs)
   as (s & x & mid2 & Run2 & CD & Tl).
 cbv zeta in Tl. destruct Tl as (_ & Tl).
 pose proof Bs as (Gt & _).
 destruct (lin3v20_price.rear_priceG ka _ _ jj dd s x ltac:(clear - K;lia) Gt CD
   (lin3v20_price.spec_gates ka jj dd ltac:(clear - K;lia) (lin3v20_tail4.large_line true n QL FD) Test)) as (RP & Rs).
 cbv zeta in RP,Rs.
 rewrite lin3f12_gap.six_gap in Tl.
 pose proof Test as (_ & Pay2 & Three & _).
 destruct (lin3f14_gap.cycle_band ka jj dd ltac:(clear - K;lia) Pay2 Three) as (G12 & G3).
 assert (Xa:lin3e368_origin.firstIndex true hh=lin3e36_res.i0K ka+aa).
 { pose proof FD as L'. apply lin3h05_origin.correct_dateO in L'.
   unfold lin3h94_tail.trailIndexO,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3h05_origin.pairsO,lin3e36_res.i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2) as H0. clear - L' H0 K. change (lin3e368_origin.origin true) with 1 in *. lia. }
 destruct (lin3xj2_ser.series_leanO true n QL (L6K ka) FD Room2 Test Ex (N.le_refl _)) as (Ser & _ & Sm & _).
 assert (Out:exists dst,mid2 -[tm]->+ dst /\
  lin3i44_pass.enteredM (lin3e395_band.initial_width (S n) FbN) (S n) true (4*PK ka+12+lin3h94_tail.turnsLeftO true (S n) hh*(PK ka+3)+tt) 3 Rr dst).
 { destruct Ser as [Ser|(Ser & T14)].
   - exact (lin3v20_trail4.four_exitO true n FbN hh aa tt _ _ Rr mid2 Ev Lc ltac:(clear - K;lia) Xa
      ltac:(clear - Room2;lia) Ser ltac:(clear;lia) Sm U4 G12 G3 RP Rs Tl).
   - exact (lin3xj2_trail.exit_leanO true n FbN hh aa tt _ _ Rr mid2 Ev Lc ltac:(clear - K;lia) Xa
      ltac:(clear - Room2;lia) Lr T14 Ser ltac:(clear;lia) Sm U4 G12 G3 RP Rs Tl). }
 destruct Out as (dst & Run3 & En).
 exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run2 Run3)|].
 split;[left;reflexivity|].
 change (lin3x03_tape.slack lin3f27_link.F1) with 0. rewrite Nat.add_0_r.
 exact (lin3x03_tape.entered_inst _ _ true _ _ _ _ En).
Qed.
End Cross.
Local Open Scope Z_scope. Local Open Scope bool_scope.
Local Opaque pK lin3e35_kap.P0K Yq Z.pow lin3h92_meter.lastTurnL.
End WidthS.
End lin3ya0_z_xj2_pass.

Module lin3xs4_line.
(* What a line level needs of its stop (LinePass): the pass over the site for any width, and a size within 8 of the short one. *)
Import Individual62 lin3r_rules lin3e221_loop lin3ex6u_y01h_free lin3ex6u_base.
Section WidthS.
Local Open Scope bool_scope. Local Open Scope nat_scope.
Definition LinePass N : Prop := exists fr qe,lin3x07_site.passF N (fun FbN=>lin3e395_band.initial_width (S N) FbN) fr qe /\ lin3x07_short.qeShort N<=qe<=lin3x07_short.qeShort N+8.
End WidthS.
End lin3xs4_line.

Module lin3xt0_lkind.
(* The kinds of row as links in a list of rows: a row of any of the older kinds or a tall row can stand in front of any later rows (link_of). *)
Import Znumtheory Zpow_facts lin3e35_kap lin3e221_loop lin3e93_sweep lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr lin3e41_fin
 lin3e288_reserve lin3e525_tick lin3h17_e546_gate lin3h22_values lin3h36_four lin3h51_adm lin3h40_route lin3ex6u_y01h_orbit lin3xg2_orbit
 lin3ex6u_y01h_free lin3xg2_free.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt lin3e39_inst.lamT Z.pow.
Section Kinds.
Lemma link_of mg d r u mm v f g : Pnx (dP d)+39+rowGrow d r u mm+4<=lin3e714_train.limit (dP d) ->
 lin3x12_guard.freeG mg d r u mm v f g \/ lin3x14_guard.free2G mg d r u mm v f g \/ lin3xt0_tall.linkAt mg (d,r,u,mm,v) f g -> lin3xt0_tall.linkAt mg (d,r,u,mm,v) f g.
Proof.
 intros W [G|[G|G]];[| |exact G];apply lin3xt0_tall.free_link;[exact (lin3x14_guard.free_two _ _ _ _ _ _ _ _ W G)|exact G].
Qed.
End Kinds.
End lin3xt0_lkind.

Module lin3xt3_lrows.
(* What an unpaid row has at its first date, for rows above the tie that are unpaid at a date 1, 2 or 3 mod 4. *)
Import Znumtheory Zpow_facts lin3e9_unit lin3e221_loop lin3e41_tow lin3h30_ladder lin3e549_gate lin3e39_inst lin3e27_geo lin3h17_e546_gate
 lin3h22_values lin3e227_upper lin3e41_fin lin3e302_pure lin3e38_lvl lin3h32_line lin3h32_rows lin3h36_four lin3i27_grow lin3i27_rect lin3i31_tower
 lin3i40_rows lin3i40_toll lin3ex6u_y01h_rows.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation APz := lin3e9_unit.AP.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lin3h22_values.amountAt lamT Z.pow lin3e83_law.pK.
Section Rows.

(* What an unpaid row has at its first date: any row index i, any row descriptor with the coordinates of row i *)
Definition dueKind (i:nat) (d:ldat) (r:Z) (u q:nat) : Prop :=
 ((q=1%nat /\ 15*lin3e772_index.chargeAt (dP d) (rowPrice d r u)<=352*4^Z.of_nat (dP d) /\ rowPrice d r u<=APz (dP d) /\ rowPrice d r u<tollL (dP d) /\ ((i<=1)%nat \/ 15*lin3e772_index.chargeAt (dP d) (rowPrice d r u)<=112*4^Z.of_nat (dP d)))
  \/ ((q=0%nat \/ q=2%nat) /\ rowPrice d r u<=APz (dP d))).
End Rows.
End lin3xt3_lrows.

Module lin3xt3_lorbit.
(* Numbers of a tower of rows in which every row above the tie may be unpaid at its first date. *)
(* The price is not in the middle class when it is in the short window, by the residue of the marker (rows two and three). *)
Import Znumtheory Zpow_facts lin3e27_geo lin3e9_inv lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3e41_tow lin3e20_zone lin3e34_tr
 lin3e41_fin lin3e288_reserve lin3e525_tick lin3h17_e546_gate lin3h22_values lin3h36_four lin3h51_adm lin3h40_route lin3ex6u_y01h_orbit.
Local Open Scope nat_scope.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation profile := lin3e584_row.profile.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Lemma no_middle P y : (15*lin3e772_index.chargeAt P y<=112*4^Z.of_nat P)%Z -> lin3e774_residue.middle P y -> False.
Proof. intros A [B _]. unfold lin3e774_residue.scale in B. lia. Qed.
Section Orbit.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Lemma row_profile k z : dscG k (S z)=profile k z.
Proof.
 destruct z as [|z];[|reflexivity]. rewrite lin3e584_row.profile_zero. reflexivity.
Qed.
Lemma two_money : (4*dM d2<=4^Z.of_nat (dP d2))%Z.
Proof.
 change (4*((4^Z.of_nat (lin3e38_lvl.PL ka 2)-(12*Z.of_nat (lin3e38_lvl.PL ka 2)+16))/4)<=4^Z.of_nat (lin3e38_lvl.PL ka 2))%Z.
 pose proof (Z.mul_div_le (4^Z.of_nat (lin3e38_lvl.PL ka 2)-(12*Z.of_nat (lin3e38_lvl.PL ka 2)+16)) 4 ltac:(clear;lia)) as A. clear - A. lia.
Qed.
Lemma row_money j : (4*dM (ds j)<=4^Z.of_nat (dP (ds j)))%Z.
Proof.
 destruct j as [|j];[|rewrite row_profile;exact (lin3f59_rows.profile_money ka j)].
 change (4*((4^Z.of_nat (lin3e38_lvl.PL ka 3)-(12*Z.of_nat (lin3e38_lvl.PL ka 3)+16))/4)<=4^Z.of_nat (lin3e38_lvl.PL ka 3))%Z.
 pose proof (Z.mul_div_le (4^Z.of_nat (lin3e38_lvl.PL ka 3)-(12*Z.of_nat (lin3e38_lvl.PL ka 3)+16)) 4 ltac:(clear;lia)) as A. clear - A. lia.
Qed.
End Orbit.
End lin3xt3_lorbit.

Module lin3xt8_root.
(* The line's root is the regular root with its limit multiplied by 16336, exactly: line_root_mass compares the two start masses. *)
(* The line's root. *)
Import lin3e27_geo lin3e39_inst lin3e38_lvl lin3w11_mass lin3exv_law lin3exv_rows.
Local Open Scope Z_scope.
Local Notation startMass := lin3e547_product.startMass.
Local Opaque lamT.
Theorem line_root_mass k : (6<=k)%nat -> 16336*lin3h68_root.startMassL true k=startMass k.
Proof. intro K. rewrite (lin3h68_root.mass_scale true k K). reflexivity. Qed.
End lin3xt8_root.

Module lin3ya3_lstop.
(* The value at marker 0 of the line's root row at the visit after the last turn. *)
Import lin3r_rules lin3w48_fast lin3e221_loop lin3ya0_free.
Local Open Scope nat_scope.
Definition lastValue (N:nat) : Z := lin3e573_order.valueAt (lin3e257_measured.lowD (level N) 3) (@lin3h15_e504_hist.due true (level N) 0) (S (lin3h92_meter.lastTurnL (level N))) 0.

Section WidthS.

End WidthS.
End lin3ya3_lstop.

Module lin3ya7_rest.
(* The rest of a line level after its stop.
   goneStop : the late ending with marker 0 of the root row spent. win_gone : the size window at that ending. stepFrom N : from the head of the line to
   the entry of the next level. *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e35_kap lin3e221_loop lin3e223_place lin3ex6u_base lin3ya0_free lin3ya3_lstop lin3ya7_exit
 lin3ya7_step lin3ya7_roots.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation limit := lin3e714_train.limit.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation QLn n := (lastTurnL (level n)).
Local Notation qeLift := lin3x07_four.qeLift.
Local Notation u4 n := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S (lin3h05_origin.pairsO true (lastTurnL (level n)))))))).
(* The ending with marker 0 of the root row spent, with its size. *)
Definition goneStop (N:nat) : Prop := latePass N /\ (lin3e227_upper.tollL (upn N)<=lastValue N)%Z /\ (lastValue N-lin3e227_upper.tollL (upn N)<=64*lin3e93_sweep.p4 (upn N))%Z.

(* The size window of the ending with marker 0 spent: rows measured to either end will do. *)
Lemma saved_le n CR h t : readyAt n CR h -> lin3e716_iter.savedCount (d0 n) (r0 n) CR h t<=CR+t.
Proof. intros (_ & Keep & _). exact (proj1 (Keep t)). Qed.
Theorem win_gone n z CR g : level n=z+7 -> CR<QLn n -> lin3x14_line.sizesLift n z CR -> g<=8*topT n z+S (QLn n) -> winOK n z CR (S (QLn n)) (qeLift n+upn n+3) g.
Proof.
 intros K Lt N G. unfold winOK. cbv zeta. destruct N as (H1 & H & Q & H4 & D & _ & Q10). destruct (lin3v05_band.top_facts (level n) z K) as (Fp & Hx & L1 & L2 & Hz & F2 & _). cbv zeta in Fp,Hx,L1,L2,Hz,F2.
 pose proof (lin3w03_size.limit_up (level n) z K) as Lu. pose proof (lin3x11_line.high_arith _ _ _ _ L1 H) as A. pose proof (lin3x11_line.small_arith _ _ _ L1 ltac:(clear - Hz Fp F2;lia)) as B.
 pose proof (lin3x11_line.low_arith _ _ _ _ _ L2 H4 D) as A2.
 assert (E:(S (S (QLn n))-CR)*(upn n+3)+(S (S (QLn n))-CR)=4*(S (S (QLn n))-CR)*(2*P0K (level n)+5)).
 { replace (upn n) with (4*(2*P0K (level n)+2)+8) by reflexivity. ring. }
 replace (S (S (QLn n))-CR) with (S (S (QLn n)-CR)) in * by (clear - Lt;lia). rewrite Nat.mul_succ_l in E.
 assert (H5:4*z<=P0K (level n)) by (pose proof (lin3v06_coarse.level_system n z K) as (_ & FZ & _);cbv zeta in FZ;clear - FZ Fp;lia).
 pose proof (lin3x14_line.floor_arith _ _ _ _ _ _ L2 H1 Hz H5) as Fl.
 rewrite (lin3x14_line.qe_lift n:qeLift n=_). assert (Up:upn n=8*P0K (level n)+16) by (unfold upperP,Pnx,PK;clear;lia).
 revert Hx F2 Lu A A2 B D Hz Q Q10 G Fp E Fl Up. generalize ((S (QLn n)-CR)*(upn n+3)) (4*S (S (QLn n)-CR)*(2*P0K (level n)+5)) (u4 n*(2*P0K (level n)+5)) (QLn n) (limit (upn n)) (topT n z) (4^(5+z)) (P0K (level n)) (upn n).
 generalize (S (QLn n)-CR). clear. intros. repeat split;[(clear - A2 F2 Fl Fp Hx Hz Q10 Up;lia)|(clear - A2 Hz Q10 Up;lia)|(clear - A F2 Fl Fp G Hx Q0 Up;lia)|(clear - A F2 Fl Fp G Hx Lu Q0 Up;lia)].
Qed.
Local Open Scope bool_scope. Local Open Scope nat_scope.
Section WidthS.

Section Checker.
(* From the head of the line to the entry of the next level. *)

Definition stepFrom (N:nat) : Prop := forall src dst0:Q*tape,c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> exists dst,src -[tm]->+ dst /\ entryF N (N-2) dst.

End Checker.
End WidthS.
End lin3ya7_rest.

Module lin3ya3_rows.
(* The tape side of a row of the line under its own deadline.
   rowEnd : what the call above needs when the row is left; any first date u and any word fv. end_cut : a paid row. end_one : a row of lin3xt3_lcut
   (paid, crossed, or spent). *)
(* A row under its own deadline: it runs, stands at m, keeps its word, and can go on. *)
Import Znumtheory Zpow_facts lin3e35_kap lin3r_rules lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3h17_e546_gate
 lin3h22_values lin3ex6u_y01h_orbit lin3ex6u_y01h_free.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Definition rowEnd (d:ldat) (r:Z) (h1 u m:nat) (fv:lin3e257_budget.fields) : Prop := forall A R t c,
 visitsV (dP d) (rowIn d r) m A -> lin3i36_visit.overV A d r R h1 t c ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  lin3e716_rear.kept d r m (lin3e659_bound.wideMarker d r (m-1)) T post
   (lin3e716_iter.rearAfter d r u (u/2) (m-u) (lin3e729_slots.slotRuns (dP d) fv (runsZ (Pnx (dP d)) t R))) /\
  (u<m /\ lin3e664_prefix.viable d r /\ lin3e318_three.rapid d /\ lin3e695_drop.linedUp d) /\
  (forall a,lin3e716_iter.canKeep d r (u+a) (lin3e716_iter.savedCount d r u (u/2) a)).
(* a paid row *)
Theorem end_cut d r i h1 q m : lin3xg2_row.cutFit d r i h1 q m -> rowEnd d r h1 (thirdDate h1+q) m (cutFields d r h1 q).
Proof.
 intros ((Hq & Fu) & (Vi & L & Ra & Li & Du) & Hu & Fit & Fo & Mk) A R t c V O.
 destruct (lin3i38_kept.cut_rowK A d r i m h1 q R t c V Hq Fu Vi L Ra Li Du Hu Fit Fo Mk O) as (T & post & dst & Run & End & Kp).
 exists T,post,dst. split;[exact Run|]. split;[exact End|]. split;[exact Kp|]. split;[exact (conj Hu (conj Vi (conj Ra Li)))|].
 exact (lin3e716_iter.keep_later d r (thirdDate h1+q) _ i Vi L Ra Du (Nat.Div0.div_le_upper_bound (thirdDate h1+q) 2 (thirdDate h1+q) ltac:(clear;lia)) Fit Fo Mk).
Qed.
(* A row of lin3xt3_lcut: paid, crossed, or spent. *)
Theorem end_one d r h1 u m fv : lin3xt3_lcut.oneRow (dP d) (rowIn d r) d r h1 m m (d,r,u,m,fv) -> rowEnd d r h1 u m fv.
Proof.
 intros C A R t c V O. destruct (lin3xt3_lcut.one_rowK A _ _ d r h1 m m _ R t c C V O) as (u' & fv' & T & post & dst & E & Hu & Run & End & Kp & _ & Vi & Ra & Li & Next).
 injection E as <- <-. exists T,post,dst. exact (conj Run (conj End (conj Kp (conj (conj Hu (conj Vi (conj Ra Li))) Next)))).
Qed.

Section Rows.

End Rows.
End lin3ya3_rows.

Module lin3yb1_rect.
(* The number lX k i u a of lin3yb1_date is the row's own valueAt, for any deck with the size of row i. *)
(* The number lX is the row's value *)
Import Znumtheory Zpow_facts lin3e9_unit lin3e221_loop lin3e41_tow lin3h30_ladder lin3e549_gate lin3e39_inst lin3e27_geo lin3h17_e546_gate
 lin3h22_values lin3e227_upper lin3e41_fin lin3e302_pure lin3e38_lvl lin3h32_line lin3h32_rows lin3h36_four lin3i27_grow lin3i27_rect lin3i31_tower
 lin3i40_rows lin3i40_toll lin3ex6u_y01h_rows.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation massR := lin3w11_mass.massR.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lin3h22_values.amountAt lamT Z.pow lin3e83_law.pK.
Theorem value_is k i d r u a W : LvD d -> dlam d=lamT (S i) -> dkap d=kapT k (S i) -> vL (lamT (S i)) (kapT k (S i)) r=W -> 16336*W=massR k i -> (a<=u)%nat -> valueAt d r u a=lin3yb1_date.lX k i u a.
Proof.
 intros D El Ek B Ma A. pose proof (lin3i43_cut.mass_at d r u a D A) as V. rewrite El,Ek,B in V. pose proof (lin3w11_mass.lam_big (S i)) as L. change (2^20) with 1048576 in L.
 unfold lin3yb1_date.lX,lin3yb1_date.lG. rewrite <-Ma. replace (gainAt (lamT (S i)) u a*(16336*W)) with (gainAt (lamT (S i)) u a*W*16336) by ring. rewrite Z.div_mul by discriminate. rewrite <-V. unfold vL.
 replace ((lamT (S i)-1)*valueAt d r u a+kapT k (S i)-kapT k (S i)) with (valueAt d r u a*(lamT (S i)-1)) by ring. rewrite Z.div_mul by lia. reflexivity.
Qed.
End lin3yb1_rect.

Module lin3yb1_zero.
(* Marker 0 of every row of the line is saved at its last visit, with nothing assumed beyond the dates. The identity between two neighbouring rows (the next row's marker 0 is four times the value) is homogeneous in the masses, so it holds for the line's masses massR / 16336 as well.
   cap_row : row i's price under the ceiling at every date before u -> the next row's marker 0 at thirdLength u - 1 is at most 2 tops, hence at most AP.
   cap_root: the root limit at date 4m+11 (a premise of rowsGiven's consumers) -> the same for row two at m. *)
Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e39_inst lin3e40_w4 lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured
 lin3e504_hist lin3e547_product lin3e549_second lin3e555_order lin3e573_order lin3e9_unit lin3w11_mass lin3w11_rows lin3exv_law lin3exv_rows
 lin3exv_edge.
Local Open Scope Z_scope.
Local Notation lG := lin3yb1_date.lG.
Local Opaque lamT kapT lin3e35_kap.P0K kap2K.
Theorem mass_row k j t : (3<=t)%nat -> mm (lamT (S j))^3*lG k (S j) (t-3) 0=Sp (lamT (S j))*Gr (lamT (S j)) (4^Z.of_nat (PL k (S (S j))))*lG k j (4*t) (2*t).
Proof.
 intro T. unfold lin3yb1_date.lG. pose proof (lamT_ge (S j)) as L. rewrite gain_base,gain_even by lia. cbn [massR]. rewrite child_form,(lam_S (S j)).
 rewrite <-(power_split (mm (lamT (S j))) t T). ring.
Qed.
Theorem mass_root k t : (3<=t)%nat -> mm (lamT 0)^3*lG k 0 (t-3) 0=Sp (lamT 0)*Gr (lamT 0) (4^Z.of_nat (PL k 1))*(gainAt (lamT 0) (4*t-1) (2*t)*startMass k).
Proof.
 intro T. unfold lin3yb1_date.lG. rewrite gain_base,(lam_S 0). pose proof (base_child k) as B. pose proof (gain_root (lamT 0) t ltac:(lia)) as G. rewrite <-(power_split (mm (lamT 0)) t T) in G.
 change (massR k 0) with (basePrice k). change (PL k 1) with (upperP k). refine (root_alg (lamT 0) _ _ _ _ _ _ _ _ B G). pose proof (lamT_ge 0) as L. intro Z0. rewrite Z0 in L. apply L. reflexivity.
Qed.
Lemma tops_ap k j : (7<=k)%nat -> 2*4^Z.of_nat (PL k (S (S j)))<=AP (PL k (S (S j))).
Proof. intro K. rewrite (lin3h78_wide.ap_form _ (regPL k (S (S j)) ltac:(lia))). pose proof (size_pow _ (size_ge k j (PeanoNat.Nat.lt_le_incl _ _ K))). lia. Qed.
Theorem cap_row k j t x x' : (7<=k)%nat -> (3<=t)%nat -> 16336*vL (lamT (S j)) (kapT k (S j)) x=lG k j (4*t) (2*t) -> 16336*vL (lamT (S (S j))) (kapT k (S (S j))) x'=lG k (S j) (t-3) 0 ->
 4*x<=4^Z.of_nat (PL k (S (S j))) -> x'<=AP (PL k (S (S (S j)))).
Proof.
 intros K T E E' H. pose proof (mass_row k j t T) as Ma. rewrite <-E,<-E' in Ma.
 assert (Lk:linked k (S j) x x').
 { split.
   - assert (N:0<=lG k j (4*t) (2*t)) by (unfold lin3yb1_date.lG;apply Z.mul_nonneg_nonneg;[apply lin3exv_edge.gain_nn,lamT_ge|exact (Z.lt_le_incl _ _ (massR_pos k j ltac:(lia)))]). rewrite <-E in N. unfold vL in N. lia.
   - unfold vL in Ma. revert Ma. generalize (mm (lamT (S j))^3) (Sp (lamT (S j))*Gr (lamT (S j)) (4^Z.of_nat (PL k (S (S j))))) ((lamT (S (S j))-1)*x'+kapT k (S (S j))) ((lamT (S j)-1)*x+kapT k (S j)). clear. intros a b c d H.
     apply (Z.mul_reg_l _ _ 16336 ltac:(lia)). replace (16336*(a*c)) with (a*(16336*c)) by ring. rewrite H. ring. }
 exact (Z.le_trans _ _ _ (next_quarter k (S j) x x' (PeanoNat.Nat.lt_le_incl _ _ K) Lk H) (tops_ap k (S j) K)).
Qed.
(* The root's last call. *)
Theorem cap_root k m x' : (7<=k)%nat -> @lin3h17_e546_gate.rootLimit true k (4*m+11) -> 16336*vL (lamT 1) (kapT k 1) x'=lG k 0 m 0 -> x'<=AP (PL k 2).
Proof.
 intros K Lim E'. set (d:=lowD k 3). set (r:=@lin3h15_e504_hist.due true k 0%nat). set (t:=(m+3)%nat). set (x:=valueAt d r (4*t-1) (2*t)).
 pose proof (proj1 (proj1 (lin3e669_origin.bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)))) as D.
 pose proof (mass_mark d r (4*t-1) (2*t) D ltac:(unfold t;lia)) as V. fold x in V.
 unfold d in V. rewrite !lin3w13_rootg.cap_row,lin3w13_rootg.lam_row in V.
 assert (V1:vL (lamT 0) (kapT k 0) x=gainAt (lamT 0) (4*t-1) (2*t)*lin3h68_root.startMassL true k).
 { change (lamT 0) with lam2. change (kapT k 0) with (kap2K k). unfold lin3h68_root.startMassL. rewrite !lin3w13_rootg.cap_form. exact V. }
 clear V.
 pose proof (mass_root k t ltac:(unfold t;lia)) as Ma. replace (t-3)%nat with m in Ma by (unfold t;lia). rewrite <-E' in Ma.
 rewrite <-(lin3xt8_root.line_root_mass k ltac:(lia)) in Ma.
 assert (Lk:linked k 0 x x').
 { split.
   - assert (N:0<=vL (lamT 0) (kapT k 0) x) by (rewrite V1;apply Z.mul_nonneg_nonneg;[apply lin3exv_edge.gain_nn,lamT_ge|exact (Z.lt_le_incl _ _ (lin3h68_root.start_positive true k ltac:(lia)))]). unfold vL in N. exact N.
   - change (Z.sub (lamT 0) 1*x+kapT k 0) with (vL (lamT 0) (kapT k 0) x). change ((lamT 1-1)*x'+kapT k 1) with (vL (lamT 1) (kapT k 1) x'). rewrite V1.
     revert Ma. generalize (mm (lamT 0)^3) (Sp (lamT 0)*Gr (lamT 0) (4^Z.of_nat (PL k 1))) (vL (lamT 1) (kapT k 1) x') (gainAt (lamT 0) (4*t-1) (2*t)) (lin3h68_root.startMassL true k). clear. intros a b c g s H.
     apply (Z.mul_reg_l _ _ 16336 ltac:(lia)). replace (16336*(a*c)) with (a*(16336*c)) by ring. rewrite H. ring. }
 assert (H:4*x<=4^Z.of_nat (PL k 1)).
 { pose proof (proj1 (lin3h68_root.full_limitL true k (4*m+11)) Lim) as F. unfold increase in F. cbv zeta in F.
   assert (Mk:lin3e259_index.markerAt 2 (4*m+11)=(2*t)%nat) by (unfold lin3e259_index.markerAt;rewrite Nat.sub_diag,Nat.add_0_l;symmetry;apply (Nat.div_unique (4*m+11+1) 2 (2*t) 0);unfold t;lia).
   rewrite Mk in F. replace (4*m+11)%nat with (4*t-1)%nat in F by (unfold t;(clear - t; lia)).
   assert (F1:vL (lamT 0) (kapT k 0) x<=limitMass k) by (rewrite V1;exact F).
   rewrite lin3w13_rootg.limit_form,lin3w13_rootg.m2_form in F1. change (vL (lamT 0) (kapT k 0) x) with (vL lam2 (kap2K k) x) in F1. rewrite lin3w13_rootg.cap_form in F1. change (PL k 1) with (upperP k).
   pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as D4.
   revert F1 D4. generalize x ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)). clear. intros. lia. }
 exact (Z.le_trans _ _ _ (next_quarter k 0 x x' (PeanoNat.Nat.lt_le_incl _ _ K) Lk H) (tops_ap k 0 K)).
Qed.
End lin3yb1_zero.

Module lin3yb1_kind.
(* The kind of a row of the line from its date. k = level n, m = the root's last call, U = lin3yb1_date.lU k m (dates), D = lM k m (deadlines), table
   index i: 0 = row two, S j = row j+3.
   The definitions row_* name the unpaid rows by price and date: missed (over AP), near its deadline, carrying (slot 3), and spent at a high or middle
   price. zero_dk : marker 0 of the next row. front_top : the last front is F1. *)
(* The unpaid rows by case, table index i, in the level's own integers. *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation threshold := lin3e304_many.threshold.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation sl := lin3yb1_date.sl.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Definition row_miss (k m i:nat) : Prop := lU k m i<lM k m i /\ (AP (lSz k i)<lP k i (lU k m i)<tollL (lSz k i))%Z.
Definition row_edge (k m i:nat) : Prop := lU k m i<lM k m i /\ (lP k i (lU k m i)<=AP (lSz k i))%Z /\ lM k m i<=lU k m i+2.
Definition row_carry (k m i:nat) : Prop := lU k m i<lM k m i /\ (lP k i (lU k m i)<=AP (lSz k i))%Z /\ sl (lU k m i)=3.
Definition row_high2 (k m i:nat) : Prop := lU k m i<lM k m i /\ (lP k i (lU k m i)<=AP (lSz k i))%Z /\ sl (lU k m i)=1 /\
 (352*4^Z.of_nat (lSz k i)<15*chargeAt (lSz k i) (lP k i (lU k m i)))%Z.
Definition row_mid2 (k m i:nat) : Prop := lU k m i<lM k m i /\ (lP k i (lU k m i)<=AP (lSz k i))%Z /\ sl (lU k m i)=1 /\ 2<=i /\
 (112*4^Z.of_nat (lSz k i)<15*chargeAt (lSz k i) (lP k i (lU k m i)))%Z.

(* a row of mass W whose price passed its ceiling has passed an eighth of its top *)
Lemma eighth P c p : (976<=P)%nat -> c=((4^Z.of_nat P-(12*Z.of_nat P+16))/4)%Z -> (c<p)%Z -> (4^Z.of_nat P<=8*p)%Z.
Proof.
 intros H E L. pose proof (lin3xv6_kind.tops P H) as T. subst c. pose proof (Z.mul_div_le (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(lia)).
 pose proof (Z.mod_pos_bound (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(lia)). pose proof (Z.div_mod (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(lia)). lia.
Qed.
(* marker 0 of the next row, from any two decks with the line's masses *)
Theorem zero_dk k i d r W d' r' W' t : 7<=k -> LvD d -> dlam d=lamT (S i) -> dkap d=kapT k (S i) -> lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) r=W -> (16336*W=lin3w11_mass.massR k i)%Z ->
 LvD d' -> dlam d'=lamT (S (S i)) -> dkap d'=kapT k (S (S i)) -> lin3e27_geo.vL (lamT (S (S i))) (kapT k (S (S i))) r'=W' -> (16336*W'=lin3w11_mass.massR k (S i))%Z ->
 3<=t -> lin3yb1_date.lOk k i (4*t)=true -> (valueAt d' r' (t-3) 0<=AP (PL k (S (S (S i)))))%Z.
Proof.
 intros K D El Ek B Ma D' El' Ek' B' Ma' T Ok. set (x:=valueAt d r (4*t) (2*t)). set (x':=valueAt d' r' (t-3) 0).
 pose proof (lin3i43_cut.mass_at d r (4*t) (2*t) D ltac:(lia)) as V. rewrite El,Ek,B in V. fold x in V.
 pose proof (lin3i43_cut.mass_at d' r' (t-3) 0 D' ltac:(lia)) as V'. rewrite El',Ek',B' in V'. fold x' in V'.
 apply (lin3yb1_zero.cap_row k i t x x' K T).
 - rewrite V. unfold lin3yb1_date.lG. rewrite <-Ma. ring.
 - rewrite V'. unfold lin3yb1_date.lG. rewrite <-Ma'. ring.
 - apply lin3yb1_date.ok_mass in Ok. replace ((4*t)/2) with (2*t) in Ok by (apply (Nat.div_unique (4*t) 2 (2*t) 0);lia).
   unfold lin3yb1_date.lG in Ok. rewrite <-Ma in Ok. assert (C:(lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) x<threshold k (S i))%Z) by (rewrite V;lia).
   unfold threshold in C. cbv zeta in C. unfold lin3e27_geo.vL in C. pose proof (lin3w11_mass.lam_big (S i)) as L. change (2^20)%Z with 1048576%Z in L.
   assert (X:(x<=(4^Z.of_nat (PL k (S (S i)))-(12*Z.of_nat (PL k (S (S i)))+16))/4)%Z).
   { revert C L. generalize (lamT (S i)) (kapT k (S i)) ((4^Z.of_nat (PL k (S (S i)))-(12*Z.of_nat (PL k (S (S i)))+16))/4)%Z. clear. intros l kp c C L. nia. }
   pose proof (Z.mul_div_le (4^Z.of_nat (PL k (S (S i)))-(12*Z.of_nat (PL k (S (S i)))+16)) 4 ltac:(lia)). lia.
Qed.

Section Kind.
Variables (n m c:nat).
Local Notation ka := (level n).
Local Notation M := (level n-6).
Local Notation U := (lU (level n) m).
Local Notation D := (lM (level n) m).
Local Notation h2x := (lin3yb1_date.h2 (level n) m).
Local Notation q2 := (lin3yb1_date.s2 (level n) m).
Local Notation Hf := (lin3yb1_date.hf (level n) m).
Local Notation qf := (lin3yb1_date.sf (level n) m).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation Mj := (Mf h2x Hf).
Hypothesis K : 9<=ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Tp : lin3yb1_date.topDatesL ka m.
Hypothesis NT : U 0<m.
Hypothesis CM : c<M.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let K9 : 9<=ka. Proof. clear - K. lia. Qed.
Lemma EM : ka=M+6. Proof. clear - K. lia. Qed.
Lemma low i : i+5<=ka -> 49<=U i. Proof. exact (lin3yb1_date.low49 ka m K9 Tp i). Qed.
Lemma date_of i : i+5<=ka -> U i=thirdDate (thirdLength (U i))+sl (U i) /\ sl (U i)<=3.
Proof. intro I. apply lin3yb1_date.split_date. pose proof (low i I). lia. Qed.
Lemma two_dt : dt2 h2x q2=U 0. Proof. exact (lin3yb1_date.two_date ka m K9 Tp). Qed.
Lemma row_dt j : j<=M -> dt Hf qf j=U (S j). Proof. exact (lin3yb1_date.row_date ka m K9 Tp j). Qed.
Lemma row_mj j : Mj j=D (S j). Proof. exact (lin3yb1_date.row_dead ka m j). Qed.
Lemma Ch : lin3xg2_rows.rowChainG M m h2x q2 c Hf qf.
Proof.
 split;[rewrite two_dt;exact NT|]. split;[|exact CM]. intros j J. rewrite (row_dt j J),row_mj. exact (lin3yb1_date.date_dead ka m (S j)).
Qed.
Lemma base2 : lin3e27_geo.vL (lamT 1) (kapT ka 1) amK=lin3h68_price.basePriceL true ka.
Proof. pose proof (lin3xg2_rows.base_two n m K Lim) as B. rewrite lin3e41_fin.lam3_T,(lin3e41_fin.kap3K_T ka) in B. exact B. Qed.
Lemma half u : u/2<=u. Proof. apply Nat.Div0.div_le_upper_bound. lia. Qed.

(* The kind picked by the numbers *)
Definition tieB (i:nat) : bool := Nat.eqb (U i) (D i).
Definition paidB (i:nat) : bool := Z.leb (tollL (lSz ka i)) (lP ka i (U i)).
Definition ff (j:nat) : lin3f27_link.front->lin3f27_link.front :=
 if tieB (S j) then lin3x20_guard.tieFront3 (qf j) else if paidB (S j) then (fun _=>lin3x12_guard.cutFront (qf j)) else (fun _=>lin3xt3_lcut.dueFront (qf j)).
Definition f2 : lin3f27_link.front->lin3f27_link.front := if paidB 0 then (fun _=>lin3x12_guard.cutFront q2) else (fun _=>lin3xt3_lcut.dueFront q2).
(* The last front: the top three rows are tied at 838, 207, 49 (residues 1, 2, 0 of the slot) *)
Lemma last_split (g:nat->lin3f27_link.front->lin3f27_link.front) a : forall b i f,lin3xg2_free.lastG g i (a+b) f=lin3xg2_free.lastG g (i+a) b (lin3xg2_free.lastG g i a f).
Proof. induction a as [|a IH];intros b i f;[rewrite Nat.add_0_r;reflexivity|]. cbn [Nat.add lin3xg2_free.lastG]. rewrite IH. f_equal. lia. Qed.
Theorem front_top f0 : lin3xg2_free.lastG ff 0 (S M) (f2 f0)=lin3f27_link.F1.
Proof.
 destruct Tp as (E7 & M7 & E6 & M6 & E5 & M5).
 assert (A:forall j,S j=ka-7 \/ S j=ka-6 \/ S j=ka-5 -> ff j=lin3x20_guard.tieFront3 (qf j)).
 { intros j H. unfold ff,tieB. replace (Nat.eqb (U (S j)) (D (S j))) with true;[reflexivity|]. symmetry. apply Nat.eqb_eq. destruct H as [H|[H|H]];rewrite H;lia. }
 replace (S M) with ((M-2)+3) by lia. rewrite last_split. cbn [lin3xg2_free.lastG]. replace (0+(M-2)) with (M-2) by lia.
 rewrite (A (M-2)),(A (S (M-2))),(A (S (S (M-2)))) by (clear - K K9;lia).
 assert (Q1:qf (M-2)=1) by (unfold lin3yb1_date.sf;replace (S (M-2)) with (ka-7) by (clear - K K9;lia);rewrite E7;reflexivity).
 assert (Q2:qf (S (M-2))=2) by (unfold lin3yb1_date.sf;replace (S (S (M-2))) with (ka-6) by lia;rewrite E6;reflexivity).
 assert (Q0:qf (S (S (M-2)))=0) by (unfold lin3yb1_date.sf;replace (S (S (S (M-2)))) with (ka-5) by lia;rewrite E5;reflexivity).
 rewrite Q1,Q2,Q0. generalize (lin3xg2_free.lastG ff 0 (M-2) (f2 f0)). intros [| |];reflexivity.
Qed.

End Kind.
End lin3yb1_kind.

Module lin3yb1_cover.
(* Every named case of a row or level is decidable. *)
(* Decidability. *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e35_kap lin3e221_loop lin3e223_place lin3ex6u_base lin3ya0_free lin3ya3_lstop lin3ya7_exit
 lin3ya7_step lin3ya7_roots lin3ya7_rest lin3ex6u_y01h_free.
Local Open Scope nat_scope.
Lemma dec_and A B : {A}+{~A} -> {B}+{~B} -> {A/\B}+{~(A/\B)}. Proof. intros [a|a] [b|b];[left;tauto|right;tauto|right;tauto|right;tauto]. Defined.
Lemma dec_or A B : {A}+{~A} -> {B}+{~B} -> {A\/B}+{~(A\/B)}. Proof. intros [a|a] [b|b];[left;tauto|left;tauto|left;tauto|right;tauto]. Defined.
Lemma dec_not A : {A}+{~A} -> {~A}+{~~A}. Proof. intros [a|a];[right;tauto|left;tauto]. Defined.
Local Ltac Zify.zify ::= lin3r_rules.zify_std. (* the terms below are transparent and stay as they are *)
Lemma ex_dec (P:nat->Prop) (d:forall j,{P j}+{~P j}) a : {exists j,j<a /\ P j}+{~exists j,j<a /\ P j}.
Proof.
 induction a as [|a IH];[right;intros (j & J & _);lia|]. destruct IH as [H|H];[left;destruct H as (j & J & Pj);exists j;split;[lia|exact Pj]|].
 destruct (d a) as [Pa|Pa];[left;exists a;split;[lia|exact Pa]|right;intros (j & J & Pj);destruct (Nat.eq_dec j a) as [->|N];[exact (Pa Pj)|apply H;exists j;split;[lia|exact Pj]]].
Defined.
Lemma ex5_dec (P:nat->Prop) (d:forall j,{P j}+{~P j}) k : {exists j,j+5<=k /\ P j}+{~exists j,j+5<=k /\ P j}.
Proof.
 destruct (ex_dec P d (k-4)) as [H|H];[left|right].
 - destruct H as (j & J & Pj). exists j. split;[lia|exact Pj].
 - intros (j & J & Pj). apply H. exists j. split;[lia|exact Pj].
Defined.
Ltac dec := match goal with
 | |- {_ /\ _}+{_} => apply dec_and;dec
 | |- {_ \/ _}+{_} => apply dec_or;dec
 | |- {~ _}+{_} => apply dec_not;dec
 | |- {(_<_)%nat}+{_} => apply lt_dec
 | |- {(_<=_)%nat}+{_} => apply le_dec
 | |- {(_=_)%nat}+{_} => apply Nat.eq_dec
 | |- {(_<_)%Z}+{_} => apply Z_lt_dec
 | |- {(_<=_)%Z}+{_} => apply Z_le_dec
 | |- {exists j,j+5<=_ /\ _}+{_} => apply ex5_dec;intro;dec
 end.

(* The endings of a line level. *)
Section WidthS.

End WidthS.
End lin3yb1_cover.

Module lin3xy1_rect.
(* The rectangles of the line's rows with the marker bound u/2 at the row's last date u = 8+4h+q. *)
Import Znumtheory Zpow_facts lin3e9_unit lin3e221_loop lin3e41_tow lin3h30_ladder lin3e549_gate lin3e39_inst lin3e302_pure lin3e27_geo
 lin3h17_e546_gate lin3h22_values lin3e227_upper lin3e41_fin.
Local Open Scope nat_scope.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Import lin3e38_lvl lin3h32_line lin3h32_rows lin3h36_four lin3i27_grow lin3i27_rect lin3i31_tower lin3i40_rows lin3i40_toll.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
Local Notation massR := lin3w11_mass.massR.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Import lin3ex6u_y01h_rows.
Local Notation rowChainG := lin3xg2_rows.rowChainG.
Local Opaque lin3h22_values.amountAt Z.pow lin3e83_law.pK.
Definition KU (Hf qf:nat->nat) (j:nat) : nat := (Uf Hf qf j/2)%nat.
Lemma half_up u : (u<=2*(u/2)+1)%nat.
Proof. pose proof (Nat.div_mod_eq u 2). pose proof (Nat.mod_upper_bound u 2 ltac:(discriminate)). lia. Qed.
Section Rows.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat).
Local Notation ka := (level n).
Local Notation d2 := (d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)).
Local Notation Uj := (Uf Hf qf).
Local Notation Kj := (KU Hf qf).
Local Notation Uu := (U2 h2x q2).
Local Notation Kk := (U2 h2x q2/2)%nat.
Hypothesis K : (9<=ka)%nat.
Hypothesis EM : (ka=M+6)%nat.
Hypothesis Lf : liftsAt ka.
Hypothesis Lim : forall Q,(Q<=4*m+11)%nat -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Ch : rowChainG M m h2x q2 c Hf qf.
Lemma K7 : (7<=ka)%nat. Proof. clear - K. lia. Qed.
Lemma kuj j : (Kj j<=Uj j)%nat. Proof. unfold KU. apply Nat.Div0.div_le_upper_bound. lia. Qed.
Lemma kuu : (Kk<=Uu)%nat. Proof. apply Nat.Div0.div_le_upper_bound. lia. Qed.
Lemma fits_all j : (j<=M-1)%nat -> lin3x12_tower.fits Uj Kj j.
Proof.
 intro J. destruct Ch as (_ & C & Cm). specialize (C (S j) ltac:(clear - J Cm;lia)). cbn [Mf] in C. unfold dt,thirdDate in C.
 unfold lin3x12_tower.fits,KU,Uf. revert C. generalize (Hf j) (Hf (S j)) (qf j) (qf (S j)). clear. intros a b p q C.
 pose proof (half_up (8+4*a+p)) as H1. pose proof (half_up (8+4*b+q)) as H2. pose proof (Nat.Div0.mul_div_le (8+4*a+p) 2). pose proof (Nat.Div0.mul_div_le (8+4*b+q) 2). lia.
Qed.
(* the price one date before the date, at the row's own marker u/2, is at most the ceiling (this is what the date means: lin3yb1_date.date_line): every table index *)
Hypothesis Px2 : lin3yb1_date.lG ka 0 Uu Kk<16336*threshold ka 1.
Hypothesis Px : forall j,(j<=M)%nat -> lin3yb1_date.lG ka (S j) (Uj j) (Kj j)<16336*threshold ka (S (S j)).
Lemma price_test i u a W : 16336*W=massR ka i -> (a<=u)%nat -> lin3yb1_date.lG ka i u a<16336*threshold ka (S i) -> priceTest (lamT (S i)) (threshold ka (S i)) (lamT (S i)^Z.of_nat u*W) a.
Proof.
 intros E A H. pose proof (lin3e40_w4.lamT_ge (S i)) as L. apply lin3i40_rows.price_gain;[lia|exact A|]. unfold lin3yb1_date.lG in H. rewrite <-E in H. revert H. generalize (gainAt (lamT (S i)) u a) (threshold ka (S i)). clear. intros g t H.
 replace (g*(16336*W)) with (16336*(g*W)) in H by ring. lia.
Qed.
Theorem rect_two : rowRect (d3K ka 17 17 0) (W2 ka) (fun u=>am ka u) Uu Kk.
Proof.
 apply (lin3x12_v_i40_rows.two_rectU ka Uu Kk K);[|exact kuu|].
 - intros u Hu. apply Lim. unfold lin3e549_bounds.callDate. pose proof (proj1 Ch) as D. unfold dt2,thirdDate in D. unfold U2 in Hu. clear - Hu D. lia.
 - rewrite lam3_T. exact (price_test 0 Uu Kk (BL ka) (lin3x12_line.line_two ka K7) kuu Px2).
Qed.
Theorem Three : rowRect (e4 ka 0) (W4 ka (lin3h30_ladder.coefAt 4 1)) (childClock (d3K ka 17 17 0) (am ka 0)) (Uj 0) (Kj 0).
Proof.
 pose proof (proj1 (proj2 Ch) 0%nat (Nat.le_0_l _)) as D. cbn [Mf] in D. unfold dt,thirdDate in D.
 pose proof (price_test 1 (Uj 0) (Kj 0) _ (lin3x12_line.line_three ka K7) (kuj 0) (Px 0%nat (Nat.le_0_l _))) as T3.
 apply (lin3xg2_three.three_clock12 ka 0 Uu Kk (Uj 0) (Kj 0) K Lf rect_two);[..|exact T3];[unfold U2;clear - D;lia|unfold Uf,U2;clear - D;lia|unfold Uf,U2;pose proof (half_up (8+4*h2x+q2)) as H1;clear - D H1;lia|exact (kuj 0%nat)].
Qed.
Local Notation x0 := (childClock (e4 ka 0) (childClock (d3K ka 17 17 0) (am ka 0) 0%nat)).
Local Notation rowG := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation XG := (XT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) x0).
Lemma price_at j : (j<M)%nat -> priceTest (lamT (S (S (S j)))) (threshold ka (S (S (S j)))) (lamT (S (S (S j)))^Z.of_nat (Uj (S j))*WG ka j) (Kj (S j)).
Proof. intro J. exact (price_test (S (S j)) (Uj (S j)) (Kj (S j)) (WG ka j) (lin3x12_line.line_mass ka j K7) (kuj (S j)) (Px (S j) J)). Qed.
Lemma tower j : (j<=M-1)%nat -> rowRect (rowG j) (WG ka j) (XG j) (Uj (S j)) (Kj (S j)).
Proof.
 pose proof (proj2 (proj2 Ch)) as CM. pose proof K7 as K7'. induction j as [|j IH];intro J.
 - destruct (fits_all 0 J) as (H1 & H2 & H3 & H4 & H5).
   exact (lin3xk4_tight.four_tightX ka 0 0 0 0 (lin3h30_ladder.coefAt 4 1) _ (Uj 0) (Kj 0) (Uj 1) (Kj 1)
     K Three H1 (Z.lt_le_incl _ _ (lin3h32_band.coef_pos 4 1)) (lin3x34_cap.deep_unit 4 1 ltac:(clear;lia) ltac:(clear;lia)) H2 (price_at 0 ltac:(clear - CM;lia)) H3 H4 H5).
 - destruct (fits_all (S j) J) as (HKU & HK1 & H16 & HU & HK). specialize (IH ltac:(clear - J;lia)).
   destruct (row_shape ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) j) as (cc & h & a & b & w & Es).
   pose proof (lin3ex6_next.carried_chain ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 ka) ltac:(clear - K7';lia) (lin3ex6_next.carried_first ka 0 ltac:(clear - K7';lia)) (S j)) as D1.
   rewrite Nat.add_succ_r in D1. cbn [lin3i27_rect.WT] in D1.
   pose proof (price_at (S j) ltac:(clear - J CM;lia)) as T.
   pose proof (lin3xk4_tight.next_tightX ka (2+j) cc h a b w 0 0 0 (WG ka j) (XG j) (Uj (S j)) (Kj (S j)) (Uj (S (S j))) (Kj (S (S j)))) as N.
   cbv zeta in N. rewrite <-Es in N. change (lin3h51_adm.towerD ka (S (2+j)) 0 0 0) with (rowG (S j)) in N.
   exact (N ltac:(clear - K7';lia) ltac:(clear - J EM;lia) IH HKU HK1 T D1 H16 HU HK).
Qed.
Theorem rects_tight j : (j<=M)%nat -> rowRect (ds j) (rowW ka j) (xs j) (Uj j) (Kj j).
Proof.
 intro J. destruct j as [|i].
 - unfold rowW. rewrite <-unit_three. exact (lin3i40_inst.rect_low3 n 80 80 0 _ _ _ Three).
 - pose proof (tower i ltac:(clear - J;lia)) as R. rewrite (lin3i31_tower.clock_eq n 80 80 0 i) in R. exact R.
Qed.
Theorem rect_twod : rowRect d2 (W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) Uu Kk.
Proof. exact (lin3i40_inst.rect_kc ka 17 17 0 80 80 0 _ _ _ _ rect_two). Qed.
(* The rectangles in the form that lin3xy1_orbit asks for. *)
Theorem rects j : (j<=M)%nat -> rowRect (ds j) (rowW ka j) (xs j) (8+4*Hf j+qf j) ((8+4*Hf j+qf j)/2).
Proof. exact (rects_tight j). Qed.
Theorem rect_down : rowRect d2 (W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) (8+4*h2x+q2) ((8+4*h2x+q2)/2).
Proof. exact rect_twod. Qed.
End Rows.
End lin3xy1_rect.

Module lin3xy2_sweep.
(* The line step over the orbit with a map (lin3xy2_mid). The sweep is a hypothesis (sweepM). *)
Import lin3e41_tow lin3e221_loop lin3r_rules lin3e20_zone lin3e223_place lin3e93_sweep lin3b2_rle lin3xy2_mid.
Local Open Scope nat_scope.
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation profile := lin3e584_row.profile.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lin3e699_guard.lastTurn
 lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns
 lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
(* What a sweep has to give, for a map B and z+3 rows in all. *)
Local Notation open_next := lin3x06_step.open_next.
Definition sweepM (n m z:nat) (B:list run->list run) (RowsP:list lin3f27_fold.rowD->Prop) : Prop :=
 let T:=dP (lin3e584_row.profile (level n) (S z)) in
 forall (FbN:N) l P0 zn (R:list run) (c:Q*tape),
 lin3w09_root.callEnd n m FbN [] (B (runsZ P0 zn R)) c -> lin3i42_end.presentAll P0 l zn -> RowsP (lin3i42_end.tieRows l zn) ->
 exists (dst:Q*tape) q' bb,c -[tm]->* dst /\ 2*T<=q'<=16*T /\ lin3i44_tape.atGM (lin3e395_band.initial_width (S n) FbN) (S n) (10+Z.of_nat (3+z)) (lin3f27_fold.liftP (3+z) (Pnx (upperP (level n))))
  (lin3f27_link.F1,bb) q' (runsZ (lin3f27_fold.liftP (length l) P0) (skipn (length l) zn) R) dst.
Theorem line_step_sweepM n m z j (Pr:lin3e93_sweep.kd->nat->nat->nat->Prop) res lc lt qs hc P g (B:list run->list run) (src dst0:Q*tape) :
 let ka:=level n in
 ka=z+7 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 Nat.even n=false -> 9<=ka -> lin3ex6u_c_x06_base.openLevel ka -> liftsAt ka ->
 lin3i25_band.irrBand n res -> lin3v17_lopen.handFacts n Pr ->
 (forall kd hd y len,Pr kd hd y len -> exists v,y=S v /\ lin3v17_lsize.handWin n v) ->
 midOrbitM n m j lc lt qs hc P g B ->
 sweepM n m z B (midT lt qs) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3f85_top.endStateM n Pr res dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros ka K Z1 Zc Odd K9 Op Lf Band HF HWn Orb SW Start Run End.
 set (T:=dP (profile ka (S z))) in *. set (Cc:=Pnx T) in *.
 assert (N4:4<=n) by (clear - K9;unfold ka,level in K9;lia).
 pose proof (line_midM n m j lc lt qs hc P g B ltac:(clear - K9;unfold ka in K9;lia) Lf Orb) as Mid.
 destruct (lin3x06_line.line_open_ten26 n j Pr res src dst0 Odd K9 Op Lf Band HF Run End)
   as (FbN & kd & hd & v & len & st & r & X & b0 & c & Run1 & HP & _ & Tn).
 destruct (HWn kd hd (S v) len HP) as (v' & Ev & HW). apply eq_add_S in Ev. subst v'.
 pose proof (progress_trans _ _ _ _ Start Run1) as Start1.
 destruct (HF kd hd (S v) len HP) as (_ & v2 & Ev2 & _ & He1 & He2 & _). apply eq_add_S in Ev2. subst v2.
 destruct (Mid FbN kd v c Start1 He1 He2 Tn)
   as (l & P0 & zn & R & c1 & gs & y & gg & u & s & p & Run2 & Ref & Pz & Erows & ET2 & Etop & Lg & Gs & Yb & Yr & Chk & Wb & Wr & LB & Sf & NS & Pw).
 fold ka in ET2,Etop,Gs,Yb,Chk,Wb,Wr,LB,Pw. replace (ka-7) with z in ET2,Etop,Gs,Yb,Chk,Wb,Wr,LB,Pw by (clear - K;lia). fold T in ET2,Etop,Gs,Yb,Chk,Wb,Wr,LB,Pw.
 destruct (SW FbN l P0 zn R c1 Ref Pz Erows) as (mid & q' & bb & Run3 & Win & At).
 set (len0:=3+z) in *. assert (Len:len0=3+z) by reflexivity. fold ka T in Win.
 pose proof (lin3v17_line.lift_top ka z (len0) K Len) as ET. fold T in ET.
 destruct (lin3v05_band.top_facts ka z K) as (_ & HT & _). cbv zeta in HT. fold T in HT.
 assert (L128:128<=T) by (clear - HT;lia).
 set (rr:=(10+Z.of_nat (len0))%Z) in *.
 assert (ET':lin3f27_fold.liftP (len0) (Pnx (upperP (level n)))=T) by exact ET.
 rewrite ET',ET2,Etop in At.
 destruct (lin3v17_lsize.line_sizes n z v s p R q' K (Nat.lt_le_incl _ _ Z1) Zc HW Win Pw Sf NS) as (A1 & A2 & A3 & A4 & A5).
 fold ka T Cc in A1,A2,A3,A4,A5.
 assert (Er:rr=(13+Z.of_nat z)%Z) by (unfold rr;rewrite Len;clear;lia).
 assert (R0:lin3f10_guard.rOK rr) by (unfold lin3f10_guard.rOK;clear - Er Zc;lia).
 assert (R2:lin3f10_guard.rOK (rr+2)) by (unfold lin3f10_guard.rOK;clear - Er Zc;lia).
 assert (He:Nat.even (S n)=true) by (rewrite Nat.even_succ,<-Nat.negb_even,Odd;reflexivity).
 destruct (lin3v11_zone.met_top_rearG _ (S n) rr T gs y gg u R mid q' bb R0 R2 L128 Gs Yb Yr Chk Wb Wr
    A1 ltac:(rewrite Lg;clear - A2 Er;lia) ltac:(rewrite Lg;exact A3) ltac:(rewrite Lg,Er;exact A4) LB At)
   as (mid2 & Run4 & Rear).
 cbv zeta in Rear. rewrite Lg in Rear. fold Cc in Rear.
 pose proof (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ Run2 Run3) Run4) as RunA.
 destruct (lin3v17_lend.line_kind_next (rr+2+1) n (jxOf n) (S z) (Wk (S n) (S z)) s p R (PEof Cc) _ _ _ mid2 ltac:(clear - Er Zc;lia) (Nat.lt_le_incl _ _ N4)
   (lin3v05_end.ice_exp n ltac:(clear - N4;lia)) Sf A5 (lin3v17_lsize.cap_line n (S z) FbN ltac:(clear - N4;lia) He)
   (progress_trans _ _ _ _ Start1 RunA) Rear) as (dst & Run5 & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Run1 (progress_trans _ _ _ _ RunA Run5))|exact Nx].
Qed.
Theorem pair_step_anySM n0 z (Pr:lin3e93_sweep.kd->nat->nat->nat->Prop) res m j lc lt qs hc P g (B:list run->list run) (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z ->
 lin3i25_band.irrBand (S n) res -> lin3v17_lopen.handFacts (S n) Pr ->
 (forall kd hd y len,Pr kd hd y len -> exists v,y=S v /\ lin3v17_lsize.handWin (S n) v) ->
 9<=S k -> liftsAt (S k) ->
 midOrbitM (S n) m j lc lt qs hc P g B ->
 sweepM (S n) m (S z) B (midT lt qs) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3f85_top.endStateM (S n) Pr res dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k Ek K4 Z1 Zc Band HF HW K17 Lf Mid SW Start Run Out.
 assert (Odd:Nat.even (S n)=false).
 { assert (E:S n=4*(k/4-1)+1).
   { pose proof (Nat.div_mod k 4 ltac:(lia)) as D. unfold k,level in *. lia. }
   rewrite E. rewrite Nat.add_1_r,Nat.even_succ,<-Nat.negb_even,Nat.even_mul. reflexivity. }
 assert (K1:level (S n)=S z+7) by (unfold k,level in *;lia).
 exact (line_step_sweepM (S n) m (S z) j Pr res lc lt qs hc P g B src dst0 K1 ltac:(lia) ltac:(lia) Odd
   ltac:(unfold k,level in *;lia) (open_next n0 K4 Lf) Lf Band HF HW Mid SW Start Run Out).
Qed.
Theorem pair_step_lowSM lowa lowb n0 z hh rc cb m j lc lt qs hc P g (B:list run->list run) (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z ->
 lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 9<=S k -> liftsAt (S k) ->
 midOrbitM (S n) m j lc lt qs hc P g B ->
 sweepM (S n) m (S z) B (midT lt qs) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k Ek K4 Z1 Zc (Band & HF & HW) K17 Lf Mid SW Start Run Out.
 exact (pair_step_anySM n0 z _ _ m j lc lt qs hc P g B src dst0 Ek K4 Z1 Zc Band HF HW K17 Lf Mid SW Start Run Out).
Qed.
End lin3xy2_sweep.

Module lin3xy2_step.
(* One line step with the rows given as a map of the free tail. rootLawM : a root law with the word before (M) and after (M1) the root's own visits;
   law_map: every root law is one. *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e35_kap lin3e221_loop lin3e223_place lin3ex6u_base lin3ya0_free lin3ya3_lstop lin3ya7_exit
 lin3ya7_roots lin3ya7_step lin3xy2_mid lin3xy2_sweep lin3b2_rle.
Local Open Scope nat_scope.
Local Notation limit := lin3e714_train.limit.
Local Notation F1 := lin3f27_link.F1.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
(* The root's side: M = the word that the call leaves, M1 = the word after the root's own visits (the same, or with row two visited once more). *)
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Definition rootLawM (n m CR h:nat) (Br:list run->list run) (f:lin3i42_link.gfront) (M M1:list run->list run) : Prop :=
 readyAt n CR h /\ h<=CR/2+1 /\ lin3e725_tag.pricesFit (d0 n) (r0 n) CR h /\
 (forall FbN X c,lin3w09_root.callEnd n m FbN [] (M X) c -> exists c1,c -[tm]->* c1 /\ refusedAt n CR h (Br (M1 X)) FbN c1) /\
 rootFoot n CR h Br f.
Theorem law_map n m CR h Br f M : rootLaw n m CR h Br f -> rootLawM n m CR h Br f M M.
Proof. intros (A & B & C & W & F). split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[|exact F]. intros FbN X c H. exact (W FbN [] (M X) c H). Qed.
(* The rows' side: a walk depends only on the values of the map. *)

Lemma walk_ext mg P f f' lo hi g n B B' : (forall X,B' X=B X) -> lin3xv4_link.walkB mg P f f' lo hi g n B -> lin3xv4_link.walkB mg P f f' lo hi g n B'.
Proof. intros E W q s Q St. destruct (W q s Q St) as (o & l & e & q' & Run & M & A & A' & D). exists o,l,e,q'. split;[exact Run|]. split;[exact M|]. split;[exact A|]. split;[exact A'|]. intro T. rewrite E. exact (D T). Qed.
(* rowsGivenM: the orbit, the word it leaves (B), the word after the root's visits (B1), the tied rows, growth gr and the walk from the front f0 to F1 *)
Definition rowsGivenM (N m CR QE:nat) (Ok:(list run->list run)->(list run->list run)->Prop) (Fr:lin3f27_link.front->Prop) : Prop := exists lc lt qs hc P g B B1 ts gr Bt,
 midOrbitM N m 80 lc lt qs hc P g B /\ Ok B B1 /\ (forall tz,midT lt qs tz -> tz=ts) /\ (forall X,B1 (rowsRuns ts X)=Bt X) /\
 ((exists gw,gr=rowsGrow gw) /\ gr+rowGrow (d0 N) (r0 N) CR (S QE)<=8*topT N (N-3)) /\
 (forall f0 lo hi,Fr f0 -> Z.to_nat (10+Z.of_nat N-536870912)+(lin3f27_fold.liftP N (Pnx (upn N))+39)<=lo -> hi+gr+4<=limit (Pnx (upn N)) ->
  lin3xv4_link.walkB 10 (Pnx (upn N)) (f0,3) (F1,3) lo hi gr N Bt).
End lin3xy2_step.

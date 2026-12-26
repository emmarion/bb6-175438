(* lin3yb7_w_yb1_tied (stage lin3yb1), header by work/lin3yb1/gen_tied.py, text by hand: A TIED ROW THAT PAYS, VISITED ONCE MORE AND READ ONE DATE LATER, for ANY row (d, r) with its rectangle (date u = deadline u, then deadline S u).
   raiseM      : what a row above a carrying row owes: from its runs at deadline m one visit gives its runs at deadline S m.  keep_raise: a kept row does (lin3xy2_tape.visited_keepM; it asks a date before m).
   tied_raise  : a tied row that pays does as well (lin3e771_retry.retry_more).
   tied_saved  : the reading with marker 0 saved at u (lin3yb7_w_xy1_row.line_tall);  tied_spent : with marker 0 gone at u (lin3xz2_tie.tied_gone);  tied_link : both, as lin3yb7_w_xy2_rows.linkM.
   The twin of lin3xz2_row.tie_visit / lin3xz2_tie.tie_reads, which name the decks of pinch and fold.  No level, no index condition, no step bound. *)
From L3 Require lin3yb7_ready.
From L3 Require lin3yb1_carry lin3yb7_w_yb1_bare lin3yb1_crows lin3x71_child lin3x34_cap lin3x34_four lin3x17_hit lin3e534_size lin3e582_route lin3e575_gate lin3e769_ready lin3e229_hit lin3h32_line lin3h30_ladder lin3xt3_lcut lin3xt3_lrows lin3xt3_lorbit lin3ya8_z_xt3_lfree lin3ya8_z_xt0_line lin3exv_edge.

From L3 Require lin3yb1_kind lin3yb1_four lin3yb1_again lin3yb1_rows2 lin3yb1_own lin3yb1_root.
From L3 Require lin3e227_relay lin3e27_geo lin3e38_lvl lin3e40_w4 lin3e227_upper lin3e9_unit lin3e318_three lin3e39_inst lin3e41_fin lin3e41_tow lin3e565_seed lin3e565_tail lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e774_land lin3e774_residue lin3e774_third lin3e786_good lin3e772_index lin3ex6_open lin3ex6u_c_i40_toll lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h17_e546_gate lin3h22_values lin3h32_rows lin3h36_four lin3h68_price lin3i27_grow lin3i31_tower lin3i37_inst lin3i37_row lin3i38_kept lin3i43_cut lin3i43_rows lin3w11_mass lin3w11_rows lin3x12_guard lin3x12_line lin3x17_row lin3x20_guard lin3xg2_orbit lin3xg2_row lin3xg2_rows lin3xk4_rows lin3xs6_z_xk4_kind lin3xs6_z_xg2_kind lin3xs6_z_f10_guard lin3xt3_lcut lin3xt3_lorbit lin3xt3_lrows lin3ya8_z_xt0_lkind lin3ya8_z_xt0_line lin3ya8_z_xt3_lfree lin3ya3_rows lin3xg2_free lin3xv6_kind lin3e304_many lin3e555_order lin3ya7_rest lin3e257_budget lin3h36_four
  lin3yb1_date lin3yb1_rect lin3yb1_zero lin3yb1_paid.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap.
Import ListNotations.
Unset Nia Cache.
Unset Lia Cache.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation threshold := lin3e304_many.threshold.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lG := lin3yb1_date.lG.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation sl := lin3yb1_date.sl.

Local Notation rowGap := lin3yb1_kind.rowGap.

Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation linkC := lin3yb1_crows.linkC.
Local Notation keepRow := lin3yb1_again.keepRow.
Local Notation rowEnd := lin3ya3_rows.rowEnd.
Local Notation FE := lin3f27_link.FE.
Local Notation rowGrow := lin3f27_link.rowGrow.
From L3 Require lin3yb7_w_xy1_row lin3yb7_w_xy1_one lin3yb7_w_xy1_orbit.
From L3 Require lin3xy2_tape lin3yb7_w_xy2_rows lin3xz2_tie lin3e771_retry lin3e766_view lin3e766_roll lin3e729_row lin3e729_caller lin3e647_price lin3e664_prefix lin3e725_tag lin3h97_row lin3h78_wide lin3e716_turn lin3f56_lean lin3e672_lean lin3e665_align lin3e695_turn lin3e695_edge lin3e663_drift lin3ex6u_c_h50_bridge lin3ex6u_c_i43_cut lin3ex6u_c_i37_row lin3i43_lean lin3i42_link lin3i49_form lin3e570_block lin3e735_plain lin3e714_train lin3e20_zone lin3ya8_z_xv4_link lin3ya8_z_xt0_tall.
Local Open Scope nat_scope.
Local Notation runM := lin3xy2_tape.runM.
Local Notation runsZ := lin3e20_zone.runsZ.
Local Notation rowIn := lin3e570_row.rowIn.
Lemma toll_nn k i : 7<=k -> (0<=lin3e227_upper.tollL (lin3e38_lvl.PL k (S i)))%Z.
Proof. intro K. pose proof (lin3h78_wide.toll_form _ (lin3e38_lvl.regPL k (S i) ltac:(lia))) as F. pose proof (lin3w11_rows.size_pow _ (proj1 (lin3e38_lvl.regPL k (S i) ltac:(lia)))) as S. lia. Qed.
Definition raiseM (d:ldat) (r:Z) (u m:nat) v o : Prop := forall T,exists w T',lin3e672_lean.walks (dP d) (rowIn d r m) [] (runM d r u m v o T) w T' /\ runsZ (dP d) w T'=runM d r u (S m) v o T.
Theorem keep_raise d r u m v o : lin3xy2_tape.keepM d r u m o -> raiseM d r u m v o.
Proof. intros K T. exact (lin3xy2_tape.visited_keepM d r u m v o T K). Qed.
Section Tied.
Variables (k i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q:nat).
Local Notation r := (xs 0).
Local Notation u := (lin3e565_seed.thirdDate h+q).
Local Notation v := (lin3i38_kept.cutFields d r h q).
Hypothesis K : 7<=k.
Hypothesis I : i<=k.
Hypothesis El : dlam d=lin3e39_inst.lamT i.
Hypothesis Ek : dkap d=lin3e39_inst.kapT k i.
Hypothesis Ep : dP d=lin3e38_lvl.PL k (S i).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Q : q<=3.
Hypothesis Age : S (dh d)<=lin3e579_speed.speed i*(u-u/2).
Hypothesis Bg : lin3yb7_ready.dateOK k i u.
Hypothesis Tl : (lin3e227_upper.tollL (dP d)<=lin3e570_row.rowPrice d r u)%Z.
Let H2 := lin3yb7_w_xy1_orbit.half2 h q.
Lemma ret_v : lin3e729_caller.returnFields d r u=v.
Proof. exact (lin3i49_form.ret_cut d r h q ltac:(lia)). Qed.
Lemma old_ok : forall a,a<u -> (lin3e570_row.rowPrice d r a<=dM d)%Z.
Proof.
 intros a A. apply (lin3e570_block.price_bounds d r a). apply (lin3ex6u_c_h50_bridge.rect_fund d W xs _ _ R a);unfold lin3e565_seed.thirdDate in A;[clear - A;lia|].
 apply Nat.Div0.div_le_mono. clear - A. lia.
Qed.
Lemma facts : lin3e664_prefix.viable d r /\ lin3e665_align.durable d r u /\ lin3e695_turn.markedFrom d r u /\ lin3e663_drift.forced d r u.
Proof.
 pose proof (lin3ex6u_c_i37_row.rect_viable d W xs _ _ R) as V. pose proof (lin3i37_row.marked_age d r u i (proj1 V) Co El Age) as M.
 destruct (lin3i37_row.turn_atoms d r u i V Ra El Li M Tl) as (F & Fo & Du & _). exact (conj V (conj Du (conj M Fo))).
Qed.
Theorem tied_raise : raiseM d r u u v None.
Proof.
 destruct facts as (V & Du & Mk & Fo). intro T.
 assert (Rdy:lin3e729_row.readyRow d r i u (S u)) by (intros _;exact (conj V (conj El (conj Ra (conj Du (conj Li Mk)))))).
 assert (St:lin3e647_price.priceStop d r (S u) u).
 { split;[lia|]. split;[right|exact old_ok]. destruct Ra as (_ & _ & _ & A & B & _). clear - A B Tl. lia. }
 pose proof (lin3e771_retry.retry_more d r i u u T St Rdy (le_n _) Tl) as Wk.
 assert (E:forall m,lin3e766_view.retryRow d r u m T=runM d r u m v None T).
 { intro m. unfold lin3e766_view.retryRow,lin3e766_roll.returnedRuns. cbv zeta. rewrite (proj2 (Z.ltb_ge _ _) Tl),Bool.andb_false_r,ret_v. reflexivity. }
 rewrite !E in Wk. eexists. exists (runM d r u (S u) v None T). split;[exact Wk|reflexivity].
Qed.
Lemma Pl : lin3e725_tag.plainRow d r.
Proof. split;[exact (lin3ex6u_c_i37_row.rect_viable _ _ _ _ _ R)|]. split;[rewrite Ep;apply lin3i43_rows.pl_mod|]. intro y. rewrite El,Ek. exact (lin3e735_plain.tier_residue k i K y). Qed.
Lemma rok1 mg : (1<=mg)%Z -> lin3xs6_z_f10_guard.rOK mg /\ lin3xs6_z_f10_guard.rOK (mg+1). Proof. unfold lin3xs6_z_f10_guard.rOK. lia. Qed.
Theorem tied_saved mg fr : (1<=mg)%Z -> (lin3e573_order.valueAt d r u 0<=lin3e9_unit.AP (dP d))%Z -> lin3ya8_z_xt0_tall.linkAt mg (d,r,u,S u,v) (fr,3) (lin3x12_guard.cutFront q,3).
Proof.
 intros Mg Sv. destruct (rok1 mg Mg) as (R0 & R1).
 refine (lin3yb7_w_xy1_row.line_tall k i d W xs h q _ K El Ek Ep R H2 (S u) mg fr I Q Ra Li Co Age Tl (Nat.lt_succ_diag_r _) _ Bg R0 R1). replace (S u-1) with u by lia. exact Sv.
Qed.
Theorem tied_spent mg fr lo hi : (1<=mg)%Z -> fr<>lin3f27_link.FV -> lin3exv_edge.spentMark d r u -> Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+rowGrow d r u (S u)+4<=lin3e714_train.limit (dP d) ->
 lin3ya8_z_xv4_link.walkB mg (dP d) (fr,3) (lin3x12_guard.cutFront q,3) lo hi (rowGrow d r u (S u)) 1 (runM d r u (S u) v None).
Proof.
 intros Mg Nf Sp Lo Hi. destruct (rok1 mg Mg) as (R0 & R1). destruct facts as (V & Du & Mk & Fo). pose proof Pl as P0.
 destruct (lin3yb7_ready.date_lean d r k i u K I Ep El Ek P0 Ra Bg) as (Cl & HA & HB & HC).
 assert (Big:976<=dP d) by (rewrite Ep;exact (proj1 (lin3e38_lvl.regPL k (S i) ltac:(lia)))).
 assert (HK:u/2<=S ((8+4*h+q)/2)).
 { unfold lin3e565_seed.thirdDate. replace (9+4*h+q) with (S (8+4*h+q)) by lia. generalize (8+4*h+q). intro a. pose proof (Nat.div_mod_eq (S a) 2). pose proof (Nat.div_mod_eq a 2). pose proof (Nat.mod_upper_bound a 2). lia. }
 pose proof (lin3ex6u_c_i43_cut.rect_prices d W xs _ _ R Ra u (proj1 (proj2 P0)) (proj2 (proj2 P0)) ltac:(pose proof (proj1 Bg) as B13;clear - B13;lia) ltac:(unfold lin3e565_seed.thirdDate;clear;lia) HK) as Pf.
 pose proof (lin3e716_turn.digits_from d r i u V El Mk Fo u (le_n _)) as Dg.
 assert (C1:1<u/2) by (apply (Nat.div_le_lower_bound u 2 2);[clear;lia|pose proof (proj1 Bg) as B13;clear - B13;lia]).
 assert (T0:(0<=lin3e227_upper.tollL (dP d))%Z) by (rewrite Ep;exact (toll_nn k i K)).
 pose proof (lin3yb7_w_xy1_row.front_cut k i d W xs h q _ K El Ek Ep R H2 (S u) (lin3f27_link.FE,3) Q (Nat.lt_succ_diag_r _)) as Fr.
 unfold lin3i42_link.rowFrontG in Fr. replace (S u-u) with 1 in Fr by (clear;lia). cbn [lin3i42_link.midG] in Fr.
 assert (P128:128<=dP d) by (clear - Big;lia). rewrite <-Fr.
 exact (lin3xz2_tie.tied_gone d r u v mg fr lo hi R0 R1 Big P0 (conj P128 (conj Li (conj HA (conj HB HC)))) Cl Dg Pf C1 T0 Sp
  (lin3yb7_w_xy1_row.slot_any k i d W xs h q _ K El Ek Ep R H2 Q) Nf Lo Hi).
Qed.
Theorem tied_link m0 : (lin3e573_order.valueAt d r u 0<=lin3e9_unit.AP (dP d))%Z \/ lin3exv_edge.spentMark d r u -> Pnx (dP d)+39+rowGrow d r u (S u)+4<=lin3e714_train.limit (dP d) ->
 lin3yb7_w_xy2_rows.linkM true d r u m0 (S u) v None (fun _=>lin3x12_guard.cutFront q).
Proof.
 intros [Sv|Sp] Rm.
 - apply lin3yb7_w_xy2_rows.link_plain;[|exact Rm]. intros mg fr Mg _ _. right;right. exact (tied_saved mg fr Mg Sv).
 - intros mg fr lo hi Mg Nf _ Lo Hi. apply tied_spent;[exact Mg|exact (Nf eq_refl)|exact Sp|clear - Lo;lia|exact Hi].
Qed.
End Tied.

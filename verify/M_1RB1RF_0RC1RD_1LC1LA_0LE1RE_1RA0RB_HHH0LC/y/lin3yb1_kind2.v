(* lin3yb1_kind2 (stage lin3yb1, by hand): ROW TWO OF THE LINE VISITED ONCE MORE, from its date and the root's own price: no test.
   Premises beyond lin3yb1_kind's: the root date C = 4m+15 (remainder 3) and rootX <= 15 X.
   again_two : row two goes on and has the link with deadline S (S m) (lin3yb1_rows2.againLink), or a gap of row two (lin3yb1_kind.rowGap at i = 0), or row_tall:
     row_tall : row two is paid, its marker 0 at S m is over AP, and it has fewer than two markers to spare at its date (the line's form of lin3xv6_cover.GAP_again_tall).
   No level, no step bound. *)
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
Definition row_tall (k m:nat) : Prop := (tollL (lSz k 0)<=lP k 0 (lU k m 0))%Z /\ (AP (lSz k 0)<lin3yb1_date.lX k 0 (S m) 0)%Z /\ (lin3yb1_date.lX k 0 (lU k m 0) (lU k m 0/2-2)<=AP (lSz k 0))%Z.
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
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)).
Local Notation Mj := (Mf h2x Hf).
Hypothesis K : 9<=ka<=ka.
Hypothesis Lf : lin3ex6_open.openReady ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Tp : lin3yb1_date.topDatesL ka m.
Hypothesis NT : U 0<m.
Hypothesis NCo : forall i,i+5<=ka -> ~lin3yb1_kind.row_corner ka m i.
Hypothesis CM : c<M.
Hypothesis Sz : rowSizes ka h2x q2 c Hf qf.
Hypothesis Ti : rowTies M c Hf qf.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let K9 : 9<=ka. Proof. clear - K. lia. Qed.
Hypothesis EC : lin3yb1_own.rootC ka=4*m+15.
Hypothesis X15 : (lin3yb1_root.rootX ka<=15*4^Z.of_nat (upperP ka))%Z.
Local Notation f2 := (lin3yb1_kind.f2 n m).
Local Notation u2 := (lin3yb1_kind.u2 n m).
Local Notation v2 := (lin3yb1_kind.v2 n m).
Let Two := lin3yb1_kind.Two n m c K Lim Tp NT NCo CM.
Let two_dt := lin3yb1_kind.two_dt n m K Tp.
Let low := lin3yb1_kind.low n m K Tp.
Let base2 := lin3yb1_kind.base2 n m K Lim.
Let Ch := lin3yb1_kind.Ch n m c K Tp NT CM.
Let val_two := lin3yb1_kind.val_two n m c K Lim Tp NT NCo CM.
Let half := lin3yb1_kind.half n m c K NT CM.
Let zero_two := lin3yb1_kind.zero_two n m c K Lim Tp NT NCo CM.
Lemma four_two : (valueAt d2 amK (S m) 0<=AP (dP d2))%Z \/ lin3exv_edge.spentMark d2 amK (S m).
Proof.
 destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). pose proof (low 0 ltac:(lia)) as L49.
 exact (lin3yb1_four.two_spent ka m d2 amK _ K7 EC (proj1 Two) El Ek Ep base2 (lin3x12_line.line_two ka K7) ltac:(lia) X15).
Qed.
Theorem again_two : ((lin3yb1_again.keepRow d2 amK u2 m /\ lin3yb1_rows2.againLink d2 amK u2 m v2 f2) \/ row_tall ka m) \/ rowGap ka m 0.
Proof.
 destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). pose proof two_dt as Edt. pose proof (low 0 ltac:(lia)) as L49.
 assert (Lt0:U 0<D 0) by (change (D 0) with (S m);lia).
 assert (Big:8*ka+400<=h2x) by exact (proj1 (proj2 (proj2 Sz))).
 pose proof (age_all ka d2 1 h2x q2 (lin3xg2_orbit.two_size n K) Big) as Age.
 assert (Pr:rowPrice d2 amK (dt2 h2x q2)=lP ka 0 (U 0)).
 { change (valueAt d2 amK (dt2 h2x q2) (dt2 h2x q2/2)=lP ka 0 (U 0)). unfold lin3yb1_date.lP. rewrite Edt. exact (val_two _ _ (half _)). }
 assert (Au:(11*4^Z.of_nat (dP d2)<=2*AP (dP d2))%Z) by (rewrite Ep;exact (lin3yb1_four.room_ap ka 0 K7)).
 unfold lin3yb1_rows2.againLink,lin3yb1_kind.f2,lin3yb1_kind.u2,lin3yb1_kind.v2. change (lin3yb1_kind.paidB n m 0) with (Z.leb (tollL (lSz ka 0)) (lP ka 0 (U 0))). destruct (Z.leb (tollL (lSz ka 0)) (lP ka 0 (U 0))) eqn:Pb.
 - left. apply Z.leb_le in Pb. assert (Tl:(tollL (dP d2)<=rowPrice d2 amK (dt2 h2x q2))%Z) by (rewrite Pr,Ep;exact Pb).
   pose proof (lin3yb1_again.keep_cut d2 amK 1 h2x q2 m (lin3xg2_orbit.fit_two n M m h2x q2 c Hf qf K Ch Sz Two Tl)) as Kp.
   destruct four_two as [Sv|Sp].
   + left. split;[exact Kp|]. intros mg fr Mg Nf _. right;right.
     refine (lin3ya8_z_xt0_line.line_tall ka 1 d2 _ _ h2x q2 K7 El Ek Ep Two (S (S m)) mg fr ltac:(lia) (proj1 Sz) (lin3xg2_orbit.two_rapid n K) (lin3i37_inst.lined_d3 ka 80 80 0 K7) (lin3xg2_orbit.compatible_two n K) Age Tl _ _ _ _ _).
     * change (thirdDate h2x+q2) with (dt2 h2x q2). rewrite Edt. lia.
     * replace (S (S m)-1) with (S m) by lia. exact Sv.
     * unfold thirdDate. lia.
     * unfold lin3xs6_z_f10_guard.rOK. lia.
     * unfold lin3xs6_z_f10_guard.rOK. lia.
   + destruct (Z_lt_ge_dec (AP (lSz ka 0)) (lin3yb1_date.lX ka 0 (U 0) (U 0/2-2))) as [Tw|Tw].
     * left. split;[exact Kp|]. intros mg fr Mg Nf _. right;right.
       assert (Kp1:lin3yb1_again.keepRow d2 amK (thirdDate h2x+q2) (S m)) by (destruct Kp as (A & B);exact (conj (Nat.lt_lt_succ_r _ _ A) B)).
       refine (lin3yb1_again.gone_paid ka 1 d2 _ _ h2x q2 (S m) mg fr K7 El Ek Ep Two ltac:(lia) (proj1 Sz) (lin3xg2_orbit.two_rapid n K) (lin3i37_inst.lined_d3 ka 80 80 0 K7) (lin3xg2_orbit.compatible_two n K) Age Tl ltac:(lia) Kp1 _ _ Au Sp _ Nf _ _).
       -- replace (S m-1) with m by lia. exact zero_two.
       -- unfold thirdDate. lia.
       -- change (thirdDate h2x+q2) with (dt2 h2x q2). rewrite Edt. apply lin3yb1_again.wide_two;[lia|]. rewrite Ep,val_two by (pose proof (half (U 0));lia). exact Tw.
       -- unfold lin3xs6_z_f10_guard.rOK. lia.
       -- unfold lin3xs6_z_f10_guard.rOK. lia.
     * right. split;[exact Pb|]. split;[|lia]. destruct Sp as (Ov & _). rewrite Ep,val_two in Ov by lia. exact Ov.
 - apply Z.leb_gt in Pb.
   destruct (Z_lt_ge_dec (AP (lSz ka 0)) (lP ka 0 (U 0))) as [A|A];[right;left;split;[exact Lt0|lia]|].
   destruct (le_lt_dec (D 0) (U 0+2)) as [Eg|Eg];[right;right;left;split;[exact Lt0|split;[lia|exact Eg]]|].
   assert (Qd:q2=sl (U 0)) by reflexivity.
   destruct (Nat.eq_dec q2 3) as [Q|Q];[right;right;right;left;split;[exact Lt0|split;[lia|rewrite <-Qd;exact Q]]|].
   assert (Q3:q2<=3) by exact (proj1 Sz).
   assert (Du:lin3xt3_lrows.dueKind 0 d2 amK (thirdDate h2x+q2) q2 \/ rowGap ka m 0).
   { unfold lin3xt3_lrows.dueKind. change (thirdDate h2x+q2) with (dt2 h2x q2). rewrite Pr,Ep. change (PL ka 2) with (lSz ka 0).
     destruct (Nat.eq_dec q2 1) as [Q1|Q1].
     - destruct (Z_lt_ge_dec (352*4^Z.of_nat (lSz ka 0)) (15*chargeAt (lSz ka 0) (lP ka 0 (U 0)))) as [H|H].
       + right;right;right;right;left. split;[exact Lt0|split;[lia|split;[rewrite <-Qd;exact Q1|exact H]]].
       + left;left. split;[exact Q1|split;[lia|split;[lia|split;[lia|left;lia]]]].
     - left;right. split;[lia|lia]. }
   destruct Du as [Du|G];[left|right;exact G].
   assert (Mp:(0<lin3h68_price.basePriceL true ka)%Z) by (pose proof (lin3x12_line.line_two ka K7);pose proof (lin3w11_mass.massR_pos ka 0 ltac:(lia));lia).
   assert (V8:(4^Z.of_nat (dP d2)<=8*rowPrice d2 amK (dt2 h2x q2))%Z).
   { rewrite Pr,Ep. destruct (proj1 (proj2 (lin3yb1_date.date_line ka m 0))) as [E|E];[lia|].
     exact (lin3yb1_kind.eighth _ (lin3yb1_date.lCeil ka 0) _ (lin3w11_rows.size_ge ka 0 K7) eq_refl E). }
   destruct (lin3yb1_paid.next_paidW ka 0 d2 amK _ (dt2 h2x q2) K7 (proj1 Two) El Ek Ep base2 Mp ltac:(lia) V8) as (Tl & _ & Fi).
   assert (Ltm:S (thirdDate h2x+q2)<m) by (change (thirdDate h2x+q2) with (dt2 h2x q2);rewrite Edt;change (D 0) with (S m) in Eg;lia).
   assert (Gd:lin3e774_residue.middle (dP d2) (rowPrice d2 amK (thirdDate h2x+q2)) -> lin3e774_land.good (dP d2) (dh d2) (lin3e774_residue.startT (dP d2) (rowPrice d2 amK (thirdDate h2x+q2)))).
   { apply (lin3e786_good.second_good ka (rowPrice d2 amK (thirdDate h2x+q2)) ltac:(clear - K;lia)).
     exact (lin3i37_row.marked_age d2 amK (thirdDate h2x+q2) 1 (proj1 Two) (lin3xg2_orbit.compatible_two n K) eq_refl Age _ _ (le_n _) (le_n _)). }
   assert (Bg1:2*(8*ka+64+8*1)<=thirdDate h2x+q2) by (unfold thirdDate;lia).
   assert (Kp:lin3yb1_again.keepRow d2 amK (S (thirdDate h2x+q2)) m).
   { refine (lin3yb1_again.keep_one (dP d2) (lin3e570_row.rowIn d2 amK) d2 amK h2x m m (S (thirdDate h2x+q2)) (lin3xt3_lcut.dueOf d2 amK (thirdDate h2x+q2)) _).
     exact (lin3xt3_lorbit.one_due n K 1 d2 _ (fun u:nat=>@lin3h22_values.amountAt true ka u) h2x q2 m (dP d2) (lin3e570_row.rowIn d2 amK) 0 ltac:(lia) El Ek Ep Two (lin3xg2_orbit.two_rapid n K)
       (lin3i37_inst.lined_d3 ka 80 80 0 K7) (lin3xg2_orbit.compatible_two n K) (lin3xt3_lorbit.two_money n) Age Bg1 Ltm Du (fun _=>Gd) Tl Fi eq_refl (fun v _=>eq_refl)). }
   left. split;[exact Kp|]. intros mg fr Mg Nf W.
   destruct four_two as [Sv|Sp].
   + left. exact (lin3ya8_z_xt3_lfree.due_free n K 1 d2 _ (fun u:nat=>@lin3h22_values.amountAt true ka u) h2x q2 (S m) 0 mg fr ltac:(lia) El Ek Ep Two (lin3xg2_orbit.two_rapid n K)
       (lin3i37_inst.lined_d3 ka 80 80 0 K7) (lin3xg2_orbit.compatible_two n K) (lin3xt3_lorbit.two_money n) Age Bg1 ltac:(lia) Du Tl Fi Sv (conj Mg (Z.le_refl _))).
   + right;right.
     pose proof (lin3ya8_z_xt3_lfree.due_free n K 1 d2 _ (fun u:nat=>@lin3h22_values.amountAt true ka u) h2x q2 m 0 mg fr ltac:(lia) El Ek Ep Two (lin3xg2_orbit.two_rapid n K)
       (lin3i37_inst.lined_d3 ka 80 80 0 K7) (lin3xg2_orbit.compatible_two n K) (lin3xt3_lorbit.two_money n) Age Bg1 Ltm Du Tl Fi zero_two (conj Mg (Z.le_refl _))) as Fg.
     assert (Pl:lin3e725_tag.plainRow d2 amK).
     { split;[exact (lin3ex6u_c_i37_row.rect_viable _ _ _ _ _ Two)|]. split;[rewrite Ep;apply lin3i43_rows.pl_mod|]. intro y. rewrite El,Ek. exact (lin3e735_plain.tier_residue ka 1 K7 y). }
     destruct (lin3i43_lean.lean_any d2 amK ka 1 (S (thirdDate h2x+q2)) K7 ltac:(lia) Ep El Ek Pl (lin3xg2_orbit.two_rapid n K) (le_S _ _ Bg1)) as (Cl & _).
     exact (lin3yb1_again.gone_free d2 amK _ (S m) _ _ mg fr Fg W Pl Cl ltac:(clear - L49 NT;lia) (conj (Nat.lt_lt_succ_r _ _ (proj1 Kp)) (proj2 Kp)) Au Sp Nf).
Qed.
End Kind.

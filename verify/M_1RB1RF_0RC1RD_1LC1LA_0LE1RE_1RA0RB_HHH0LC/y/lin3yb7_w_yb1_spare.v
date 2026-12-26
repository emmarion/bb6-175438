(* lin3yb7_w_yb1_spare (stage lin3yb1), written by work/lin3yb1/gen_tall.py: A PAID LINE ROW VISITED ONCE MORE WITH MARKER 0 GONE, NO MARKERS TO SPARE ASKED.
   gone_paid6 : lin3xy0_line.gone_paid_any with any marker bound K0, 7+4h+q <= 2 K0 (the premise of lin3yb7_w_xy1_one.gone_paid).
   paid_kind6 : lin3yb7_w_xy1_cone.paid_kind, its raised link from "marker 0 at the deadline saved or spent" alone.   No level, no step bound. *)
Module Gone.
From L3 Require lin3yb7_ready.
From L3 Require lin3yb7_w_xy1_row lin3xy0_link lin3yb1_again lin3ya8_z_xt0_tall lin3e663_drift lin3e716_turn lin3xi2_gone lin3xf5_mark lin3h97_row lin3h78_wide lin3w11_rows lin3e38_lvl lin3ex6u_c_i37_row lin3ex6u_c_i43_cut lin3ex6u_c_x12_guard lin3i37_row lin3i43_lean lin3i43_rows lin3e735_plain lin3x12_guard lin3x17_row lin3i38_kept lin3e579_class lin3e579_speed lin3i42_link lin3e42_fast lin3exv_edge.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e570_row lin3e573_order lin3e659_bound lin3e695_drop lin3e716_iter lin3e318_three lin3e39_inst lin3e9_unit lin3e725_tag lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation linkAt := lin3ya8_z_xt0_tall.linkAt.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation keepRow := lin3yb1_again.keepRow.
Local Opaque valueAt wideMarker.
Theorem gone_paid6 k i (d:ldat) W (x:nat->Z) h q h1 mg fr K0 : 7+4*h+q<=2*K0 -> 7<=k -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) -> lin3x17_row.rowRect d W x (8+4*h+q) K0 ->
 i<=k -> q<=3 -> rapid d -> linedUp d -> lin3e579_class.compatible d -> S (dh d)<=lin3e579_speed.speed i*(thirdDate h+q-(thirdDate h+q)/2) -> (tollL (dP d)<=rowPrice d (x 0%nat) (thirdDate h+q))%Z -> 5<=h1 ->
 keepRow d (x 0%nat) (thirdDate h+q) h1 -> (valueAt d (x 0%nat) (h1-1)%nat 0%nat<=AP (dP d))%Z -> lin3yb7_ready.dateOK k i (thirdDate h+q) -> (11*4^Z.of_nat (dP d)<=2*AP (dP d))%Z -> spentMark d (x 0%nat) h1 ->
 fr<>FV -> rOK mg -> rOK (mg+1) ->
 linkAt mg (d,x 0%nat,thirdDate h+q,S h1,lin3i38_kept.cutFields d (x 0%nat) h q) (fr,3) (lin3x12_guard.cutFront q,3).
Proof.
 intros HK0 Hk El Ek Ep R HI Q Ra Lu Co Age Tl H5 Kp Pos Ub Au Sp Nf R0 R1. pose proof (proj1 Kp) as UM. set (u:=thirdDate h+q) in *. set (r:=x 0%nat) in *.
 assert (P4:(dP d mod 4=0)%nat) by (rewrite Ep;apply lin3i43_rows.pl_mod).
 assert (Rs:forall y,((dlam d*y+dkap d) mod 4=3)%Z) by (intro y;rewrite El,Ek;exact (lin3e735_plain.tier_residue k i Hk y)).
 assert (HK:(u/2<=S K0)%nat).
 { unfold u,lin3e565_seed.thirdDate. pose proof (Nat.Div0.mul_div_le (9+4*h+q) 2) as Hd. revert HK0 Hd. generalize ((9+4*h+q)/2)%nat. clear. intros. lia. }
 pose proof (lin3ex6u_c_i37_row.rect_viable d W x _ _ R) as V. assert (Pl:plainRow d r) by exact (conj V (conj P4 Rs)).
 pose proof (lin3i37_row.marked_age d r u i (proj1 V) Co El Age) as Mk.
 pose proof (lin3ex6u_c_i43_cut.rect_prices d W x _ _ R Ra u P4 Rs ltac:(pose proof (proj1 Ub) as U13;clear - U13;lia) ltac:(unfold u,lin3e565_seed.thirdDate;clear;lia) HK) as Pf.
 destruct (lin3yb7_ready.date_lean d r k i u Hk HI Ep El Ek Pl Ra Ub) as (Cl & HA & HB & HC).
 pose proof (lin3e38_lvl.regPL k (S i) ltac:(lia)) as Rz. rewrite <-Ep in Rz.
 assert (Big:976<=dP d) by exact (proj1 Rz). assert (P1:128<=dP d) by (clear -Big;lia).
 pose proof (lin3h78_wide.toll_form _ Rz) as Tf. pose proof (lin3h78_wide.ap_form _ Rz) as Af. pose proof (lin3w11_rows.size_pow _ (proj1 Rz)) as S0.
 assert (T0:(0<=tollL (dP d))%Z) by lia. assert (Ap:(AP (dP d)<rowPrice d r u)%Z) by lia.
 destruct (lin3e663_drift.reached_bar d r u (u/2) (le_n _) Ap) as (Fo & _).
 pose proof (lin3e716_turn.digits_from d r i u V El Mk Fo h1 ltac:(clear -UM;lia)) as Dg.
 assert (T1:1<wideMarker d r (h1-1)).
 { destruct Sp as (_ & _ & A0 & A1). apply lin3xf5_mark.marker_two;[apply (Nat.div_le_lower_bound (h1-1) 2 2);lia|lia|lia]. }
 pose proof (lin3ya8_z_xt0_tall.tall_layers d r i u h1 Pl El Ra Lu Mk Tl Pf ltac:(pose proof (proj1 Ub) as U13;clear - U13;lia) UM Pos) as Gd.
 pose proof (lin3ya8_z_xt0_tall.last_tall d r u h1 Pl ltac:(pose proof (proj1 Ub) as U13;clear - U13;lia) UM) as La. pose proof (lin3ya8_z_xt0_tall.saved_tall d r u h1 ltac:(pose proof (proj1 Ub) as U13;clear - U13;lia) UM) as St.
 assert (Et:exists a,h1-u=S a) by (exists (h1-u-1);lia). destruct Et as (a & Et). rewrite Et in Gd,La,St. assert (Em:u+S a=h1) by (clear -Et UM;lia).
 pose proof (lin3yb7_w_xy1_row.front_cut k i d W x h q K0 Hk El Ek Ep R HK0 h1 (fr,3%nat) Q UM) as Fr.
 unfold lin3i42_link.rowFrontG in Fr. fold u r in Fr. replace (h1-u)%nat with (S a) in Fr by (symmetry;exact Et). cbn [lin3i42_link.midG] in Fr.
 exact (lin3xy0_link.tall_gone_link d r u h1 a _ mg fr _ R0 R1 Big Pl (conj P1 (conj Lu (conj HA (conj HB HC)))) Cl Dg Em Gd La ltac:(rewrite St;exact T1) T0 Sp (lin3yb7_w_xy1_row.slot_any k i d W x h q K0 Hk El Ek Ep R HK0 Q) Fr Nf).
Qed.
End Gone.
Import Gone.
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
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q D0 pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Hypothesis K : 9<=ka<=ka.
Hypothesis I : S i<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Bw : lin3e27_geo.vL (lamT (S i)) (kapT ka (S i)) r=W.
Hypothesis Mp : (0<W)%Z.
Hypothesis Q : q<=3.
Hypothesis Big : lin3yb7_ready.dateOK ka (S i) u.
Hypothesis Zero : (valueAt d r (D0-1) 0<=AP (dP d))%Z.
Hypothesis Upm : u<pm.
Hypothesis Pm : pm<=D0<=S pm.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma Age : S (dh d)<=lin3e579_speed.speed (S i)*(u-u/2). Proof. exact (lin3yb7_ready.date_age ka d (S i) u Dh Big). Qed.
Lemma Bg : lin3yb7_ready.dateOK ka (S i) u. Proof. exact Big. Qed.
Lemma u5 : 5<=u. Proof. unfold thirdDate. clear. lia. Qed.
Lemma Au : (11*4^Z.of_nat (dP d)<=2*AP (dP d))%Z. Proof. rewrite Ep. exact (lin3yb1_four.room_ap ka i K7). Qed.
Lemma keep_more a b w : keepRow d r w a -> a<=b -> keepRow d r w b.
Proof. intros (A & B) H. exact (conj (Nat.lt_le_trans _ _ _ A H) B). Qed.
Lemma Pl : lin3e725_tag.plainRow d r.
Proof. split;[exact (lin3ex6u_c_i37_row.rect_viable _ _ _ _ _ R)|]. split;[rewrite Ep;apply lin3i43_rows.pl_mod|]. intro y. rewrite El,Ek. exact (lin3e735_plain.tier_residue ka (S i) K7 y). Qed.
Lemma rok1 mg : (1<=mg)%Z -> lin3xs6_z_f10_guard.rOK mg /\ lin3xs6_z_f10_guard.rOK (mg+1). Proof. unfold lin3xs6_z_f10_guard.rOK. lia. Qed.
(* PAID *)
Theorem paid_kind6 : (tollL (dP d)<=rowPrice d r u)%Z ->
 rowEnd d r h u pm (cutFields d r h q) /\ keepRow d r u pm /\ linkC false d r u D0 D0 (cutFields d r h q) (fun _=>lin3x12_guard.cutFront q) /\
 ((valueAt d r D0 0<=AP (dP d))%Z \/ spentMark d r D0 -> linkC true d r u D0 (S D0) (cutFields d r h q) (fun _=>lin3x12_guard.cutFront q)).
Proof.
 intro Tl. pose proof (lin3yb7_w_xy1_one.fit_rect d r W xs h q _ R (lin3yb7_w_xy1_orbit.half2 _ _) eq_refl (S i) pm Q El Ra Li Co Age Tl Upm) as Ft. pose proof (lin3yb1_again.keep_cut d r (S i) h q pm Ft) as Kp.
 split;[exact (lin3ya3_rows.end_cut d r (S i) h q pm Ft)|]. split;[exact Kp|]. split.
 - intros mg fr Mg _ _. right;right. destruct (rok1 mg Mg) as (R0 & R1).
   exact (lin3yb7_w_xy1_row.line_tall ka (S i) d W xs h q _ K7 El Ek Ep R (lin3yb7_w_xy1_orbit.half2 _ _) D0 mg fr I Q Ra Li Co Age Tl ltac:(clear - Upm Pm;lia) Zero Bg R0 R1).
 - intros Sv mg fr Mg Nf _. right;right. destruct (rok1 mg Mg) as (R0 & R1). destruct Sv as [Sv|Sp].
   + refine (lin3yb7_w_xy1_row.line_tall ka (S i) d W xs h q _ K7 El Ek Ep R (lin3yb7_w_xy1_orbit.half2 _ _) (S D0) mg fr I Q Ra Li Co Age Tl ltac:(clear - Upm Pm;lia) _ Bg R0 R1).
     replace (S D0-1) with D0 by (clear;lia). exact Sv.
   + refine (gone_paid6 ka (S i) d W xs h q D0 mg fr _ (lin3yb7_w_xy1_orbit.half2 _ _) K7 El Ek Ep R I Q Ra Li Co Age Tl ltac:(pose proof u5 as U5;clear - U5 Upm Pm;lia) (keep_more pm D0 u Kp (proj1 Pm)) Zero Bg Au Sp (Nf eq_refl) R0 R1).
Qed.
End One.

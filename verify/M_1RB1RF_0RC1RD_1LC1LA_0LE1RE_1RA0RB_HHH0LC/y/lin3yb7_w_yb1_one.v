(* lin3yb7_w_yb1_one (stage lin3yb1, by hand): ONE ROW OF THE LINE THAT IS NOT TIED, on any deck with the row's numbers: k = level n, table index i, first date u = thirdDate h + q, true last call D0, pass deadline pm (pm = D0 or D0 - 1, row two).
   paid_kind, due_kind, carry_kind : pass (rowEnd, or carryEnd at a date 0 mod 4), the row can go on (keepRow), the link with deadline D0, and the link with ONE MORE visit (S D0),
     the last from: marker 0 at D0 is saved or gone (lin3exv_edge.spentMark), and for a paid row two markers to spare or marker 0 saved.
   ready_two, ready_three : the test above up to 23/8 for rows two and three (lin3x17_hit.hitO; lin3x34_four.frozen_four).  No level, no step bound. *)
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
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) (5+2*h).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Bw : lin3e27_geo.vL (lamT (S i)) (kapT ka (S i)) r=W.
Hypothesis Mp : (0<W)%Z.
Hypothesis Q : q<=3.
Hypothesis Big : 8*ka+400<=h.
Hypothesis Zero : (valueAt d r (D0-1) 0<=AP (dP d))%Z.
Hypothesis Upm : u<pm.
Hypothesis Pm : pm<=D0<=S pm.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma Age : S (dh d)<=lin3e579_speed.speed (S i)*(u-u/2). Proof. exact (age_all ka d (S i) h q Dh Big). Qed.
Lemma Bg : 2*(8*ka+64+8*S i)<=u. Proof. pose proof Big as B. unfold thirdDate. clear - B I. lia. Qed.
Lemma u5 : 5<=u. Proof. unfold thirdDate. clear. lia. Qed.
Lemma Au : (11*4^Z.of_nat (dP d)<=2*AP (dP d))%Z. Proof. rewrite Ep. exact (lin3yb1_four.room_ap ka i K7). Qed.
Lemma keep_more a b w : keepRow d r w a -> a<=b -> keepRow d r w b.
Proof. intros (A & B) H. exact (conj (Nat.lt_le_trans _ _ _ A H) B). Qed.
Lemma Pl : lin3e725_tag.plainRow d r.
Proof. split;[exact (lin3ex6u_c_i37_row.rect_viable _ _ _ _ _ R)|]. split;[rewrite Ep;apply lin3i43_rows.pl_mod|]. intro y. rewrite El,Ek. exact (lin3e735_plain.tier_residue ka (S i) K7 y). Qed.
Lemma rok1 mg : (1<=mg)%Z -> lin3xs6_z_f10_guard.rOK mg /\ lin3xs6_z_f10_guard.rOK (mg+1). Proof. unfold lin3xs6_z_f10_guard.rOK. lia. Qed.
(* PAID *)
Theorem paid_kind : (tollL (dP d)<=rowPrice d r u)%Z ->
 rowEnd d r h u pm (cutFields d r h q) /\ keepRow d r u pm /\ linkC false d r u D0 D0 (cutFields d r h q) (fun _=>lin3x12_guard.cutFront q) /\
 ((valueAt d r D0 0<=AP (dP d))%Z \/ spentMark d r D0 /\ (AP (dP d)<valueAt d r u (u/2-2))%Z -> linkC true d r u D0 (S D0) (cutFields d r h q) (fun _=>lin3x12_guard.cutFront q)).
Proof.
 intro Tl. pose proof (lin3xg2_row.fit_rect d r W xs h q R eq_refl (S i) pm Q El Ra Li Co Age Tl Upm) as Ft. pose proof (lin3yb1_again.keep_cut d r (S i) h q pm Ft) as Kp.
 split;[exact (lin3ya3_rows.end_cut d r (S i) h q pm Ft)|]. split;[exact Kp|]. split.
 - intros mg fr Mg _ _. right;right. destruct (rok1 mg Mg) as (R0 & R1).
   exact (lin3ya8_z_xt0_line.line_tall ka (S i) d W xs h q K7 El Ek Ep R D0 mg fr I Q Ra Li Co Age Tl ltac:(clear - Upm Pm;lia) Zero Bg R0 R1).
 - intros Sv mg fr Mg Nf _. right;right. destruct (rok1 mg Mg) as (R0 & R1). destruct Sv as [Sv|(Sp & Tw)].
   + refine (lin3ya8_z_xt0_line.line_tall ka (S i) d W xs h q K7 El Ek Ep R (S D0) mg fr I Q Ra Li Co Age Tl ltac:(clear - Upm Pm;lia) _ Bg R0 R1).
     replace (S D0-1) with D0 by (clear;lia). exact Sv.
   + refine (lin3yb1_again.gone_paid ka (S i) d W xs h q D0 mg fr K7 El Ek Ep R I Q Ra Li Co Age Tl ltac:(pose proof u5 as U5;clear - U5 Upm Pm;lia) (keep_more pm D0 u Kp (proj1 Pm)) Zero Bg Au Sp _ (Nf eq_refl) R0 R1).
     apply lin3yb1_again.wide_two;[pose proof u5 as U5;clear - U5;lia|exact Tw].
Qed.
(* UNPAID *)
Hypothesis V8 : (4^Z.of_nat (dP d)<=8*rowPrice d r u)%Z.
Hypothesis Eg : u+2<D0.
Lemma Next : (tollL (dP d)<=rowPrice d r (S u))%Z /\ exists jT,jT+1<=S u/2 /\ (tollL (dP d)<=valueAt d r (S u) jT)%Z.
Proof. destruct (lin3yb1_paid.next_paidW ka i d r W u K7 (proj1 R) El Ek Ep Bw Mp u5 V8) as (A & _ & B). exact (conj A B). Qed.
Lemma Lt1 : S u<pm. Proof. clear - Eg Pm. lia. Qed.
(* one more visit of a row whose guard is the free one *)
Lemma free_more v f mg fr : (1<=mg)%Z -> lin3xs6_z_x12_guard.freeG mg d r (S u) D0 v (fr,3) (f,3) -> rowGrow d r (S u) D0+4<=lin3e714_train.limit (dP d) -> keepRow d r (S u) pm -> spentMark d r D0 -> fr<>lin3f27_link.FV ->
 lin3ya8_z_xt0_tall.linkAt mg (d,r,S u,S D0,v) (fr,3) (f,3).
Proof.
 intros Mg Fg Wn Kp Sp Nf. pose proof Pl as P0.
 destruct (lin3i43_lean.lean_any d r ka (S i) (S u) K7 I Ep El Ek P0 Ra (le_S _ _ Bg)) as (Cl & _).
 exact (lin3yb1_again.gone_free d r (S u) D0 _ _ mg fr Fg Wn P0 Cl ltac:(pose proof u5 as U5;clear - U5 Eg;lia) (keep_more pm D0 (S u) Kp (proj1 Pm)) Au Sp Nf).
Qed.
Theorem due_kind : lin3xt3_lrows.dueKind i d r u q -> (q=1 -> lin3e774_residue.middle (dP d) (rowPrice d r u) -> lin3e774_land.good (dP d) (dh d) (lin3e774_residue.startT (dP d) (rowPrice d r u))) ->
 rowEnd d r h (S u) pm (lin3xt3_lcut.dueOf d r u) /\ keepRow d r (S u) pm /\ linkC false d r (S u) D0 D0 (lin3xt3_lcut.dueOf d r u) (fun _=>lin3xt3_lcut.dueFront q) /\
 ((valueAt d r D0 0<=AP (dP d))%Z \/ spentMark d r D0 -> linkC true d r (S u) D0 (S D0) (lin3xt3_lcut.dueOf d r u) (fun _=>lin3xt3_lcut.dueFront q)).
Proof.
 intros Du Gd. destruct Next as (Tl & Fi).
 pose proof (lin3xt3_lorbit.one_due n K (S i) d W xs h q pm (dP d) (lin3e570_row.rowIn d r) i I El Ek Ep R Ra Li Co Mny Age Bg Lt1 Du Gd Tl Fi eq_refl (fun v _=>eq_refl)) as O1.
 pose proof (lin3yb1_again.keep_one _ _ _ _ _ _ _ _ _ O1) as Kp.
 assert (F0:forall mg fr,(1<=mg)%Z -> lin3xs6_z_x12_guard.freeG mg d r (S u) D0 (lin3xt3_lcut.dueOf d r u) (fr,3) (lin3xt3_lcut.dueFront q,3)).
 { intros mg fr Mg. pose proof (lin3ya8_z_xt3_lfree.due_free n K (S i) d W xs h q (D0-1) i mg fr I El Ek Ep R Ra Li Co Mny Age Bg ltac:(clear - Eg;lia) Du Tl Fi Zero (conj Mg (Z.le_refl _))) as F.
   replace (S (D0-1)) with D0 in F by (clear - Eg;lia). exact F. }
 split;[exact (lin3ya3_rows.end_one d r h (S u) pm _ O1)|]. split;[exact Kp|]. split;[intros mg fr Mg _ _;left;exact (F0 mg fr Mg)|].
 intros Sv mg fr Mg Nf Wn. destruct Sv as [Sv|Sp].
 - left. exact (lin3ya8_z_xt3_lfree.due_free n K (S i) d W xs h q D0 i mg fr I El Ek Ep R Ra Li Co Mny Age Bg ltac:(clear - Eg;lia) Du Tl Fi Sv (conj Mg (Z.le_refl _))).
 - right;right. exact (free_more _ _ mg fr Mg (F0 mg fr Mg) Wn Kp Sp (Nf eq_refl)).
Qed.
(* CARRY *)
Hypothesis Low : (rowPrice d r u<tollL (dP d))%Z.
Theorem carry_kind : q=3 -> (rowPrice d r u<=AP (dP d))%Z -> (2*rowPrice d r u<=11*4^Z.of_nat (dP d))%Z ->
 (lin3e774_residue.middle (dP d) (rowPrice d r u) -> lin3e774_land.good (dP d) (dh d) (lin3e774_residue.startT (dP d) (rowPrice d r u))) ->
 (rowPrice d r u<5*4^Z.of_nat (dP d))%Z \/ (forall b c,lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (10+4*h) (5+2*h)) b -> lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (S (10+4*h)) (5+2*h)) c ->
   (0<=lin3e229_hit.hitY (dP d) b c (rowPrice d r u))%Z -> (8*lin3e229_hit.hitY (dP d) b c (rowPrice d r u)+8<=23*4^Z.of_nat (2*S (dP d)+2))%Z -> lin3e582_route.childReady (2*S (dP d)+2) (lin3e229_hit.hitY (dP d) b c (rowPrice d r u))) ->
 lin3yb1_carry.carryEnd d r h (S u) pm (lin3yb1_carry.bareOf d r u h) /\ keepRow d r (S u) pm /\ linkC false d r (S u) D0 D0 (lin3yb1_carry.bareOf d r u h) (fun _=>FE) /\
 ((valueAt d r D0 0<=AP (dP d))%Z \/ spentMark d r D0 -> linkC true d r (S u) D0 (S D0) (lin3yb1_carry.bareOf d r u h) (fun _=>FE)).
Proof.
 intros Q3. pose proof R as R'. pose proof Age as Ag. pose proof Bg as Bg'. pose proof Eg as Eg'. pose proof Lt1 as Lt'. destruct Next as (Tl & jT & Fi). pose proof Low as Lw. pose proof free_more as Fm.
 rewrite Q3 in *. intros Cp C11 Gd Rd.
 assert (Rdy:lin3e769_ready.slotReady (dP d) (rowPrice d r (thirdDate h+3)) (lin3e570_slots.feeAt d r (thirdDate h))).
 { destruct Rd as [Rd|Rd].
   - exact (lin3yb7_w_yb1_bare.rdy_five ka (S i) d W xs h D0 jT K7 I Ep R' Mny Ag ltac:(clear - Eg';lia) C11 Fi Rd).
   - apply (lin3yb7_w_yb1_bare.rdy_room ka (S i) d W xs h D0 jT K7 I Ep R' Mny Ag ltac:(clear - Eg';lia) C11 Fi). apply Rd.
     + exact (lin3yb7_w_yb1_bare.mass_b ka (S i) d W xs h D0 jT K7 I Ep R' Ag ltac:(clear - Eg';lia) Fi).
     + exact (lin3yb7_w_yb1_bare.mass_c ka (S i) d W xs h D0 jT K7 I Ep R' Ag ltac:(clear - Eg';lia) Fi). }
 destruct (lin3yb7_w_yb1_bare.row_carries ka (S i) d W xs h D0 jT K7 I El Ep R' Ra Li Co Ag ltac:(clear - Eg';lia) C11 Lw Tl Fi Gd Rdy pm Lt') as (Ce & Kp).
 assert (F0:forall mg fr,(1<=mg)%Z -> lin3xs6_z_x12_guard.freeG mg d r (S (thirdDate h+3)) D0 (lin3yb1_carry.bareOf d r (thirdDate h+3) h) (fr,3) (FE,3)).
 { intros mg fr Mg. pose proof (lin3yb7_w_yb1_bare.bare_free ka (S i) d W xs h (D0-1) jT K7 I El Ek Ep R' Ra Li Co Mny Ag (lin3yb7_ready.date_old _ _ _ Bg') ltac:(clear - Eg';lia) Cp C11 Tl Fi Zero mg fr (conj Mg (Z.le_refl _))) as F.
   replace (S (D0-1)) with D0 in F by (clear - Eg';lia). exact F. }
 split;[exact Ce|]. split;[exact Kp|]. split;[intros mg fr Mg _ _;left;exact (F0 mg fr Mg)|].
 intros Sv mg fr Mg Nf Wn. destruct Sv as [Sv|Sp].
 - left. exact (lin3yb7_w_yb1_bare.bare_free ka (S i) d W xs h D0 jT K7 I El Ek Ep R' Ra Li Co Mny Ag (lin3yb7_ready.date_old _ _ _ Bg') ltac:(clear - Eg';lia) Cp C11 Tl Fi Sv mg fr (conj Mg (Z.le_refl _))).
 - right;right. exact (Fm _ _ mg fr Mg (F0 mg fr Mg) Wn Kp Sp (Nf eq_refl)).
Qed.
End One.
(* THE WORD ABOVE ROWS TWO AND THREE: tests up to 23/8 *)
Theorem ready_two k h d b c x : 7<=k -> dlam d=lin3e39_inst.lam3 -> dkap d=lin3e39_inst.kap3K k -> dP d=lin3e514_deficit.upstairs k -> let W:=lin3h32_rows.W2 k in
 lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (10+4*h) (5+2*h)) b -> lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (S (10+4*h)) (5+2*h)) c ->
 (0<=lin3e229_hit.hitY (dP d) b c x)%Z -> (8*lin3e229_hit.hitY (dP d) b c x+8<=23*4^Z.of_nat (2*S (dP d)+2))%Z -> lin3e582_route.childReady (2*S (dP d)+2) (lin3e229_hit.hitY (dP d) b c x).
Proof.
 intros K El Ek Ep W Mb Mc Y0 Y1. unfold lin3h32_line.massG in Mb,Mc. rewrite El,Ek in Mb,Mc. rewrite Ep in *. assert (A:3*(5+2*h)<=2*(10+4*h)+2) by lia. revert Mb Mc A Y0 Y1. unfold W. generalize (10+4*h) (5+2*h). intros u a Mb Mc A Y0 Y1.
 destruct (lin3x17_hit.hitO k u a b c x ltac:(lia) A Mb Mc Y0) as (j & Wn). unfold lin3e534_size.extent in Wn. exact (lin3x71_child.root_room _ j j 0 _ Y0 Y1 Wn).
Qed.
Theorem ready_three k h d b c x : 7<=k -> dlam d=lamT 2 -> dkap d=kapT k 2 -> dP d=PL k 3 -> let W:=lin3h36_four.W4 k (lin3h30_ladder.coefAt 4 1) in
 lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (10+4*h) (5+2*h)) b -> lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (S (10+4*h)) (5+2*h)) c ->
 (0<=lin3e229_hit.hitY (dP d) b c x)%Z -> (8*lin3e229_hit.hitY (dP d) b c x+8<=23*4^Z.of_nat (2*S (dP d)+2))%Z -> lin3e582_route.childReady (2*S (dP d)+2) (lin3e229_hit.hitY (dP d) b c x).
Proof.
 intros K El Ek Ep W Mb Mc Y0 Y1. unfold lin3h32_line.massG in Mb,Mc. rewrite El,Ek in Mb,Mc. rewrite Ep in *. apply lin3e769_ready.room_ready;[exact Y0|exact Y1|].
 set (u:=10+4*h) in *. set (a:=5+2*h) in *.
 assert (F:forall w y,a<=w -> lin3e27_geo.vL (lamT 2) (kapT k 2) y=(lin3h32_line.cfL (lamT 2) w a*W)%Z -> lin3e27_geo.vL (lamT 2) (kapT k 2) y=lin3x34_four.massF k (3+2*(w-a)) (1+2*(w-a)) a).
 { intros w y A E. apply lin3x34_cap.mass_three. replace (3+2*(w-a)) with (4-1+2*(w-a)) by lia. rewrite <-(lin3x34_cap.coef_three 4 1 w a ltac:(lia) A). rewrite E. unfold W,lin3h36_four.W4.
   generalize (lin3h32_line.cfL (lamT 2) w a) (lin3h30_ladder.coefAt 4 1). intros. ring. }
 pose proof (F u b ltac:(unfold u,a;lia) Mb) as Fb. pose proof (F (S u) c ltac:(unfold u,a;lia) Mc) as Fc.
 replace (3+2*(S u-a)) with (3+2*(u-a)+2) in Fc by (unfold u,a;lia). replace (1+2*(S u-a)) with (1+2*(u-a)+2) in Fc by (unfold u,a;lia).
 exact (lin3x34_four.frozen_four k (3+2*(u-a)) (1+2*(u-a)) a b c x K ltac:(unfold u,a;lia) Fb Fc Y0).
Qed.

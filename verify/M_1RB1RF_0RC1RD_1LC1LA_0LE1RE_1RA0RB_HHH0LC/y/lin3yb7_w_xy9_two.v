(* lin3yb7_w_xy9_two (stage lin3xy9), written by work/lin3xy9/gen_two.py from lin3yb7_w_xy1_cone (Section One): THE UNPAID ROW WHOSE DEADLINE IS TWO DATES AFTER ITS OWN (u + 2 <= D0; before: u + 2 < D0).
   due_free2 / bare_free2 : the free guard of lin3yb7_w_xy1_one.due_free / lin3yb7_w_yb1_bare.bare_free at a deadline one after the row's second date.  Their premise S x < mm was a bound of the proof: the guard only needs a rewind layer, S x < S mm.
   due_kind2 / carry_kind2 : lin3yb7_w_xy1_cone.due_kind / carry_kind for u + 2 <= D0, given that the pass has room for the second date (S u < pm; every row but row two, where pm = D0).
   No level, no step bound.  The date premise Big is kept. *)
From L3 Require lin3yb7_ready lin3yb7_cut.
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

(* THE FREE GUARD OF A ROW AT ITS SECOND DATE S x, FOR ANY DEADLINE ABOVE IT (S x <= mm; the laws of lin3yb7_w_xy1_due1 / due2 / lin3yb7_w_yb1_bare had S x < mm, which their guards never use) *)
Section Free.
Variables (k i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q m jT K0:nat).
Local Notation r := (xs 0).
Local Notation x := (thirdDate h+q).
Hypothesis K : 7<=k.
Hypothesis HK0 : 7+4*h+q<=2*K0.
Hypothesis I : i<=k.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) K0.
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Lu : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Age : S (dh d)<=lin3e579_speed.speed i*(x-x/2).
Hypothesis Ub : lin3yb7_ready.dateOK k i x.
Hypothesis J : S x<=m.
Hypothesis Cap : (rowPrice d r x<=AP (dP d))%Z.
Hypothesis Tl : (tollL (dP d)<=rowPrice d r (S x))%Z.
Hypothesis Tw : jT+1<=S x/2 /\ (tollL (dP d)<=valueAt d r (S x) jT)%Z.
Hypothesis Zero : (valueAt d r m 0<=AP (dP d))%Z.
Lemma guard2 mg fr v : (1<=mg<=mg)%Z -> lin3e695_turn.markedFrom d r (S x) -> lin3e725_tag.pricesFit d r (S x) (S x/2) -> lin3i42_link.botOKG (dP d) (FE,3) v ->
 forall lo hi,Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+rowGrow d r (S x) (S m)+4<=lin3e714_train.limit (dP d) -> lin3xs6_z_i42_link.rowGuardG mg d r (S x) (S m) v (fr,3) lo hi.
Proof.
 intros Mg Mk Pf Sl lo hi Lo Hi. pose proof (lin3ex6u_c_i37_row.rect_viable d W xs _ _ R) as Vi.
 assert (A:lin3xs6_z_f10_guard.rOK mg /\ lin3xs6_z_f10_guard.rOK (mg+1)) by (unfold lin3xs6_z_f10_guard.rOK;clear - Mg;lia).
 apply (lin3xs6_z_w10_size.mg_free 1 mg);[exact (proj1 A)|exact (proj2 A)|lia|]. destruct (lin3xs6_z_i43_rows.rOKn 1 ltac:(lia)) as (R0 & R1).
 assert (P4:dP d mod 4=0) by (rewrite Ep;apply lin3i43_rows.pl_mod). assert (Pl:lin3e725_tag.plainRow d r) by (split;[exact Vi|split;[exact P4|intro y;rewrite El,Ek;exact (lin3e735_plain.tier_residue k i K y)]]).
 apply (lin3yb7_cut.cut_guard_lean d r i (S x) (S m) jT Vi) with (k:=k);[rewrite Ep;apply lin3i43_rows.pl_mod|intro y;rewrite El,Ek;exact (lin3e735_plain.tier_residue k i K y)|exact El|exact Ra|exact Lu|exact Mk|exact Tl|exact Pf|unfold thirdDate;clear;lia|clear - J;lia
  |replace (S m-1) with m by (clear;lia);exact Zero|exact Tw|exact K|exact I|exact Ep|exact (lin3yb7_ready.date_lean d r k i (S x) K I Ep El Ek Pl Ra (lin3yb7_ready.date_up k i x (S x) (le_S _ _ (le_n _)) Ub))|exact R0|exact R1|exact Sl|clear - Lo;lia|clear - Hi;lia].
Qed.
End Free.
Lemma due_free2 ka (i:nat) d W xs h q mm i0 mg fr K0 : 7<=ka -> 7+4*h+q<=2*K0 -> i<=ka -> dlam d=lamT i -> dkap d=kapT ka i -> dP d=PL ka (S i) -> lin3x17_row.rowRect d W xs (8+4*h+q) K0 -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d ->
 (4*dM d<=4^Z.of_nat (dP d))%Z -> S (dh d)<=lin3e579_speed.speed i*(thirdDate h+q-(thirdDate h+q)/2) -> lin3yb7_ready.dateOK ka i (thirdDate h+q) ->
 S (thirdDate h+q)<=mm -> lin3xt3_lrows.dueKind i0 d (xs O) (thirdDate h+q) q -> (tollL (dP d)<=rowPrice d (xs O) (S (thirdDate h+q)))%Z ->
 (exists jT,jT+1<=S (thirdDate h+q)/2 /\ (tollL (dP d)<=valueAt d (xs O) (S (thirdDate h+q)) jT)%Z) ->
 (valueAt d (xs O) mm 0<=AP (dP d))%Z -> (1<=mg<=mg)%Z ->
 lin3xs6_z_x12_guard.freeG mg d (xs O) (S (thirdDate h+q)) (S mm) (lin3xt3_lcut.dueOf d (xs O) (thirdDate h+q)) (fr,3) (lin3xt3_lcut.dueFront q,3).
Proof.
 intros K7 HK0 I El Ek Ep R Ra Li Co Mny Ag Bg Lt Du Tl (jT & J1 & T1) Ze Mg lo hi Lo Hi.
 assert (J2:forall y,S y<S (S y)) by (clear;lia). assert (Et:exists t,S mm-S (thirdDate h+q)=S t) by (exists (mm-S (thirdDate h+q));clear - Lt;lia). destruct Et as (t & Et).
 destruct Du as [(Q & Edg & Cp & Lw & Md)|(Q & Cp)].
 - rewrite (lin3xt3_lcut.due_even d _ h q Q). subst q. set (x:=thirdDate h+1) in *.
   split.
   + apply (guard2 ka i d W xs h 1 mm jT K0);try assumption;[exact (conj J1 T1)|eapply lin3yb7_w_xy1_due1.Mk1 with (m:=S (S x));eauto;clear - HK0;lia|eapply lin3yb7_w_xy1_due1.fits1 with (m:=S (S x));eauto;clear - HK0;lia|eapply lin3yb7_w_xy1_due1.slot_u with (m:=S (S x));eauto;clear - HK0;lia].
   + unfold lin3i42_link.rowFrontG. rewrite Et. destruct (lin3e767_fund.phase_one d (xs 0) x) as [].
     * unfold x,lin3e565_tail.thirdLength,thirdDate. pose proof (Nat.div_mod (9+4*h+1-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (9+4*h+1-9) 4 ltac:(lia)). lia.
     * unfold x,lin3xf4_cut.spentOf. rewrite lin3i49_form.ret_cut by lia. rewrite (lin3i41_prices.fields_fee d (xs 0) h ltac:(rewrite El;apply lin3e40_w4.lamT_ge)). reflexivity.
 - rewrite (lin3xt3_lcut.due_odd d _ h q Q). set (x:=thirdDate h+q) in *.
   assert (Sl:lin3i42_link.botOKG (dP d) (FE,3) (lin3w36_row.crossOf d (xs 0) x) /\ lin3i42_link.botG (FE,3) (lin3w36_row.crossOf d (xs 0) x)=(lin3xt3_lcut.dueFront q,3)) by (eapply lin3yb7_w_xy1_due2.slot_x with (m:=S (S x));eauto).
   split.
   + apply (guard2 ka i d W xs h q mm jT K0);try assumption;[exact (conj J1 T1)|eapply lin3yb7_w_xy1_due2.Mk1 with (m:=S (S x));eauto|eapply lin3yb7_w_xy1_due2.fits1 with (m:=S (S x));eauto|exact (proj1 Sl)].
   + unfold lin3i42_link.rowFrontG. rewrite Et. exact (proj2 Sl).
Qed.
Lemma bare_free2 k i d W xs h m jT : 7<=k -> i<=k -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) -> lin3x17_row.rowRect d W xs (8+4*h+3) (5+2*h) -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d ->
 (4*dM d<=4^Z.of_nat (dP d))%Z -> S (dh d)<=lin3e579_speed.speed i*(thirdDate h+3-(thirdDate h+3)/2) -> lin3yb7_ready.dateOK k i (thirdDate h+3) -> S (thirdDate h+3)<=m ->
 (rowPrice d (xs O) (thirdDate h+3)<=AP (dP d))%Z -> (2*rowPrice d (xs O) (thirdDate h+3)<=11*4^Z.of_nat (dP d))%Z -> (tollL (dP d)<=rowPrice d (xs O) (S (thirdDate h+3)))%Z ->
 jT+1<=S (thirdDate h+3)/2 /\ (tollL (dP d)<=valueAt d (xs O) (S (thirdDate h+3)) jT)%Z -> (valueAt d (xs O) m 0<=AP (dP d))%Z ->
 forall mg fr,(1<=mg<=mg)%Z -> lin3xs6_z_x12_guard.freeG mg d (xs O) (S (thirdDate h+3)) (S m) (lin3yb1_carry.bareOf d (xs O) (thirdDate h+3) h) (fr,3) (FE,3).
Proof.
 intros K I El Ek Ep R Ra Lu Co Mny Ag Ub J Cap C11 Tl Tw Ze mg fr Mg lo hi Lo Hi. set (x:=thirdDate h+3) in *. assert (J2:S x<S (S x)) by (clear;lia).
 split.
 - apply (guard2 k i d W xs h 3 m jT (5+2*h));try assumption;[clear;lia|eapply lin3yb7_w_yb1_bare.Mk1 with (m:=S (S x));eauto|eapply lin3yb7_w_yb1_bare.fits1 with (m:=S (S x));eauto|eapply lin3yb7_w_yb1_bare.slot_x with (m:=S (S x));eauto].
 - unfold lin3i42_link.rowFrontG. destruct (S m-S x) as [|t] eqn:Et;[clear - Et J;lia|]. reflexivity.
Qed.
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
Hypothesis Upm : S u<pm.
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
(* UNPAID *)
Hypothesis V8 : (4^Z.of_nat (dP d)<=8*rowPrice d r u)%Z.
Hypothesis Eg : u+2<=D0.
Lemma Next : (tollL (dP d)<=rowPrice d r (S u))%Z /\ exists jT,jT+1<=S u/2 /\ (tollL (dP d)<=valueAt d r (S u) jT)%Z.
Proof. destruct (lin3yb1_paid.next_paidW ka i d r W u K7 (proj1 R) El Ek Ep Bw Mp u5 V8) as (A & _ & B). exact (conj A B). Qed.
Lemma Lt1 : S u<pm. Proof. exact Upm. Qed.
(* one more visit of a row whose guard is the free one *)
Lemma free_more v f mg fr : (1<=mg)%Z -> lin3xs6_z_x12_guard.freeG mg d r (S u) D0 v (fr,3) (f,3) -> rowGrow d r (S u) D0+4<=lin3e714_train.limit (dP d) -> keepRow d r (S u) pm -> spentMark d r D0 -> fr<>lin3f27_link.FV ->
 lin3ya8_z_xt0_tall.linkAt mg (d,r,S u,S D0,v) (fr,3) (f,3).
Proof.
 intros Mg Fg Wn Kp Sp Nf. pose proof Pl as P0.
 destruct (lin3yb7_ready.date_lean d r ka (S i) (S u) K7 I Ep El Ek P0 Ra (lin3yb7_ready.date_up ka (S i) u (S u) (le_S _ _ (le_n _)) Bg)) as (Cl & _).
 exact (lin3yb1_again.gone_free d r (S u) D0 _ _ mg fr Fg Wn P0 Cl ltac:(pose proof u5 as U5;clear - U5 Eg;lia) (keep_more pm D0 (S u) Kp (proj1 Pm)) Au Sp Nf).
Qed.
Theorem due_kind2 : forall i0,lin3xt3_lrows.dueKind i0 d r u q -> (q=1 -> lin3e774_residue.middle (dP d) (rowPrice d r u) -> lin3e774_land.good (dP d) (dh d) (lin3e774_residue.startT (dP d) (rowPrice d r u))) ->
 rowEnd d r h (S u) pm (lin3xt3_lcut.dueOf d r u) /\ keepRow d r (S u) pm /\ linkC false d r (S u) D0 D0 (lin3xt3_lcut.dueOf d r u) (fun _=>lin3xt3_lcut.dueFront q) /\
 ((valueAt d r D0 0<=AP (dP d))%Z \/ spentMark d r D0 -> linkC true d r (S u) D0 (S D0) (lin3xt3_lcut.dueOf d r u) (fun _=>lin3xt3_lcut.dueFront q)).
Proof.
 intros i0 Du Gd. destruct Next as (Tl & Fi).
 pose proof (lin3yb7_w_xy1_one.one_due ka (S i) d W xs h q pm (dP d) (lin3e570_row.rowIn d r) i0 _ K7 (lin3yb7_w_xy1_orbit.half2 _ _) I El Ek Ep R Ra Li Co Mny Age Bg Lt1 Du Gd Tl Fi eq_refl (fun v _=>eq_refl)) as O1.
 pose proof (lin3yb1_again.keep_one _ _ _ _ _ _ _ _ _ O1) as Kp.
 assert (F0:forall mg fr,(1<=mg)%Z -> lin3xs6_z_x12_guard.freeG mg d r (S u) D0 (lin3xt3_lcut.dueOf d r u) (fr,3) (lin3xt3_lcut.dueFront q,3)).
 { intros mg fr Mg. pose proof (due_free2 ka (S i) d W xs h q (D0-1) i0 mg fr _ K7 (lin3yb7_w_xy1_orbit.half2 _ _) I El Ek Ep R Ra Li Co Mny Age Bg ltac:(clear - Eg;lia) Du Tl Fi Zero (conj Mg (Z.le_refl _))) as F.
   replace (S (D0-1)) with D0 in F by (clear - Eg;lia). exact F. }
 split;[exact (lin3ya3_rows.end_one d r h (S u) pm _ O1)|]. split;[exact Kp|]. split;[intros mg fr Mg _ _;left;exact (F0 mg fr Mg)|].
 intros Sv mg fr Mg Nf Wn. destruct Sv as [Sv|Sp].
 - left. exact (due_free2 ka (S i) d W xs h q D0 i0 mg fr _ K7 (lin3yb7_w_xy1_orbit.half2 _ _) I El Ek Ep R Ra Li Co Mny Age Bg ltac:(clear - Eg;lia) Du Tl Fi Sv (conj Mg (Z.le_refl _))).
 - right;right. exact (free_more _ _ mg fr Mg (F0 mg fr Mg) Wn Kp Sp (Nf eq_refl)).
Qed.
(* CARRY *)
Hypothesis Low : (rowPrice d r u<tollL (dP d))%Z.
Theorem carry_kind2 : q=3 -> (rowPrice d r u<=AP (dP d))%Z -> (2*rowPrice d r u<=11*4^Z.of_nat (dP d))%Z ->
 (lin3e774_residue.middle (dP d) (rowPrice d r u) -> lin3e774_land.good (dP d) (dh d) (lin3e774_residue.startT (dP d) (rowPrice d r u))) ->
 (rowPrice d r u<5*4^Z.of_nat (dP d))%Z \/ (forall b c,lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (10+4*h) (5+2*h)) b -> lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (S (10+4*h)) (5+2*h)) c ->
   (0<=lin3e229_hit.hitY (dP d) b c (rowPrice d r u))%Z -> (8*lin3e229_hit.hitY (dP d) b c (rowPrice d r u)+8<=23*4^Z.of_nat (2*S (dP d)+2))%Z -> lin3e582_route.childReady (2*S (dP d)+2) (lin3e229_hit.hitY (dP d) b c (rowPrice d r u))) ->
 lin3yb1_carry.carryEnd d r h (S u) pm (lin3yb1_carry.bareOf d r u h) /\ keepRow d r (S u) pm /\ linkC false d r (S u) D0 D0 (lin3yb1_carry.bareOf d r u h) (fun _=>FE) /\
 ((valueAt d r D0 0<=AP (dP d))%Z \/ spentMark d r D0 -> linkC true d r (S u) D0 (S D0) (lin3yb1_carry.bareOf d r u h) (fun _=>FE)).
Proof.
 intros Q3. pose proof R as R'. pose proof Age as Ag. pose proof Bg as Bg'. pose proof Eg as Eg'. pose proof Lt1 as Lt'. destruct Next as (Tl & jT & Fi). pose proof Low as Lw. pose proof free_more as Fm.
 rewrite Q3 in *. replace ((8+4*h+3)/2) with (5+2*h) in R' by (apply (Nat.div_unique _ 2 _ 1);clear;lia). intros Cp C11 Gd Rd.
 assert (Rdy:lin3e769_ready.slotReady (dP d) (rowPrice d r (thirdDate h+3)) (lin3e570_slots.feeAt d r (thirdDate h))).
 { destruct Rd as [Rd|Rd].
   - exact (lin3yb7_w_yb1_bare.rdy_five ka (S i) d W xs h (S D0) jT K7 I Ep R' Mny Ag ltac:(clear - Eg';lia) C11 Fi Rd).
   - apply (lin3yb7_w_yb1_bare.rdy_room ka (S i) d W xs h (S D0) jT K7 I Ep R' Mny Ag ltac:(clear - Eg';lia) C11 Fi). apply Rd.
     + exact (lin3yb7_w_yb1_bare.mass_b ka (S i) d W xs h (S D0) jT K7 I Ep R' Ag ltac:(clear - Eg';lia) Fi).
     + exact (lin3yb7_w_yb1_bare.mass_c ka (S i) d W xs h (S D0) jT K7 I Ep R' Ag ltac:(clear - Eg';lia) Fi). }
 destruct (lin3yb7_w_yb1_bare.row_carries ka (S i) d W xs h (S D0) jT K7 I El Ep R' Ra Li Co Ag ltac:(clear - Eg';lia) C11 Lw Tl Fi Gd Rdy pm Lt') as (Ce & Kp).
 assert (F0:forall mg fr,(1<=mg)%Z -> lin3xs6_z_x12_guard.freeG mg d r (S (thirdDate h+3)) D0 (lin3yb1_carry.bareOf d r (thirdDate h+3) h) (fr,3) (FE,3)).
 { intros mg fr Mg. pose proof (bare_free2 ka (S i) d W xs h (D0-1) jT K7 I El Ek Ep R' Ra Li Co Mny Ag Bg' ltac:(clear - Eg';lia) Cp C11 Tl Fi Zero mg fr (conj Mg (Z.le_refl _))) as F.
   replace (S (D0-1)) with D0 in F by (clear - Eg';lia). exact F. }
 split;[exact Ce|]. split;[exact Kp|]. split;[intros mg fr Mg _ _;left;exact (F0 mg fr Mg)|].
 intros Sv mg fr Mg Nf Wn. destruct Sv as [Sv|Sp].
 - left. exact (bare_free2 ka (S i) d W xs h D0 jT K7 I El Ek Ep R' Ra Li Co Mny Ag Bg' ltac:(clear - Eg';lia) Cp C11 Tl Fi Sv mg fr (conj Mg (Z.le_refl _))).
 - right;right. exact (Fm _ _ mg fr Mg (F0 mg fr Mg) Wn Kp Sp (Nf eq_refl)).
Qed.
End One.

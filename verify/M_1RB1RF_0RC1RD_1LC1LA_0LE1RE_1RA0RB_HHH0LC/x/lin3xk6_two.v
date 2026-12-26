(* lin3xk6_two (written by work/lin3xk6/gen_two.py): A ROW LEANED AT ITS FIRST DATE x=thirdDate h (1 mod 4), 8*4^P < price <= 9*4^P, on a price rectangle (row index i and level k variables):
   shape_n: the row is a cutsN row; lean_guard2: the guard of lin3x29_debris.row_restL with the saved count one lower (x/2, not (S x)/2); two_debris: the slot left is leanRear with drop scale P-1. *)
From L3 Require lin3xk6_cut lin3xk6_link lin3e774_inside lin3e774_residue lin3e774_land lin3e772_index lin3e772_rich lin3e38_sz lin3xe5_cut lin3x12_guard lin3w10_size lin3w08_guard lin3f10_guard lin3i41_prices lin3e767_fund lin3e729_caller lin3x04_spent lin3e669_align lin3xe5_cut lin3e579_speed lin3e42_fast.
From L3 Require lin3e105_skel lin3e20_zone lin3e227_upper lin3e27_geo lin3e288_reserve lin3e302_pure lin3e304_many lin3e305_room lin3e318_three lin3e35_kap lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e40_x lin3e41_tow lin3e549_gate lin3e555_order lin3e565_seed lin3e566_stream lin3e570_block lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e659_bound lin3e664_prefix lin3e669_align lin3e672_lean lin3e695_drop lin3e695_turn lin3e707_token lin3e714_train lin3e722_price lin3e725_tag lin3e735_plain lin3e93_sweep lin3e9_inv lin3e9_unit lin3f27_fold lin3f27_link lin3f54_fee lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h68_price lin3h70_third lin3i12_rows lin3i27_rect lin3i37_row lin3i38_kept lin3i38_root lin3i42_link lin3i43_cut lin3i43_lean lin3i43_rows lin3v11_tie lin3v15_empty lin3w09_cut lin3w18_low lin3w36_row lin3x17_row lin3ex6u_c_h50_bridge lin3ex6u_c_i37_row lin3x92_cap lin3x92_scan lin3xb1_again lin3xb7_cut lin3xb7_link.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h30_ladder lin3e549_gate lin3e39_inst lin3e20_zone lin3e9_inv lin3e302_pure lin3e27_geo lin3h17_e546_gate lin3h22_values lin3e227_upper.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e38_lvl lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i27_rect.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation massG := lin3h32_line.massG.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation row_scale := lin3e305_room.row_scale.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation rowGuardG := lin3i42_link.rowGuardG.
Local Notation rowFrontG := lin3i42_link.rowFrontG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Unset Lia Cache.
Unset Nia Cache.
Local Notation viable := lin3e664_prefix.viable.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation pricesFit := lin3e725_tag.pricesFit.
From L3 Require lin3d25_window lin3s6_kd lin3e35_hcr lin3x11_debok lin3x11_guard lin3x11_rowm lin3x29_debris lin3v13_scan lin3e766_growth lin3e766_turn lin3e766_lean lin3e108_l1 lin3e108_end lin3e715_saved lin3e716_rear lin3e716_iter lin3e663_drift lin3e663_rate lin3e675_zero lin3e664_head lin3h78_wide lin3e678_scale lin3e678_range lin3s7_blk lin3e42_fast lin3e38_lvk lin3e57_fun lin3k_phi lin3e24_law lin3e9_unit lin3i43_root lin3h97_row lin3i43_lean lin3b2_rle lin3f10_guard lin3xe5_cut.
Section Two.
Variables (k i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h m:nat).
Local Notation r := (xs 0%nat).
Local Notation x := (thirdDate h).
Local Notation P := (dP d).
Local Notation prx := (valueAt d (xs 0%nat) (thirdDate h) (thirdDate h/2)).
Hypothesis K : (7<=k)%nat.
Hypothesis I : (i<=k)%nat.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis R : rowRect d W xs (8+4*h+0) (5+2*h).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Lu : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Mny : 4*dM d<=4^Z.of_nat (dP d).
Hypothesis Age : (S (dh d)<=lin3e579_speed.speed i*(x-x/2))%nat.
Hypothesis Ub : (2*(8*k+64+8*i)<=x)%nat.
Hypothesis J : (S x<m)%nat.
Hypothesis Band : 8*4^Z.of_nat P<prx<=9*4^Z.of_nat P.
Hypothesis Zero : valueAt d r m 0<=APz P.
Hypothesis Cls : 0<=Z.of_N (lin3e15_ucls.ub (dcl d))<=3 /\ 0<=lin3e15_cross.uD (dcl d)<=1000.
Lemma odd_x : (x mod 2=1)%nat.
Proof. unfold thirdDate. replace (9+4*h)%nat with (1+(4+2*h)*2)%nat by lia. rewrite Nat.Div0.mod_add. reflexivity. Qed.
Lemma half_x : (x/2=4+2*h)%nat.
Proof. unfold thirdDate. symmetry. apply (Nat.div_unique (9+4*h) 2 (4+2*h) 1);lia. Qed.
Lemma half_sx : (S x/2=S (x/2))%nat.
Proof. rewrite half_x. unfold thirdDate. symmetry. apply (Nat.div_unique (S (9+4*h)) 2 (S (4+2*h)) 0);lia. Qed.
Lemma V : viable d r. Proof. exact (lin3ex6u_c_i37_row.rect_viable d W xs _ _ R). Qed.
Lemma Mk : lin3e695_turn.markedFrom d r x. Proof. exact (lin3i37_row.marked_age d r x i (proj1 V) Co El Age). Qed.
Lemma P4 : (dP d mod 4=0)%nat. Proof. rewrite Ep. apply lin3i43_rows.pl_mod. Qed.
Lemma Rs y : (dlam d*y+dkap d) mod 4=3. Proof. rewrite El,Ek. exact (lin3e735_plain.tier_residue k i K y). Qed.
Lemma Pl : lin3e725_tag.plainRow d r. Proof. exact (conj V (conj P4 Rs)). Qed.
Lemma lam2 : 2<=dlam d. Proof. rewrite El. apply lin3e40_w4.lamT_ge. Qed.
Lemma sizeA : lin3e42_fast.RegA P. Proof. exact (proj1 (proj2 R)). Qed.
Lemma sizeR : lin3e38_sz.RegSz P. Proof. exact (proj1 sizeA). Qed.
Lemma bigP : (976<=P)%nat. Proof. exact (proj1 sizeR). Qed.
Lemma fund a : (a<=x-1)%nat -> lin3e570_row.rowFund d r a.
Proof.
 intro Ha. apply (lin3ex6u_c_h50_bridge.rect_fund d W xs _ _ R a);unfold thirdDate in Ha;[clear - Ha;lia|].
 apply (Nat.le_trans _ ((0+(4+2*h)*2)/2));[apply Nat.Div0.div_le_mono;clear - Ha;lia|]. rewrite Nat.div_add by discriminate. clear. change (0/2)%nat with 0%nat. lia.
Qed.
Lemma early a : (1<=a<x)%nat -> lin3e722_price.earlyPrice (dP d) (rowPrice d r a).
Proof.
 intro Ha. destruct (lin3e570_block.price_bounds _ _ _ (fund a ltac:(clear - Ha;lia))) as [L0 U0].
 split;[exact L0|]. split;[pose proof Mny as M;clear - M U0;lia|].
 exact (lin3e725_tag.plain_digit d r a (a/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le a 2);clear - Ha H;lia)).
Qed.
(* number facts at size P *)
Lemma forms : APz P=8*4^Z.of_nat P-3*Z.of_nat P-12 /\ 3*tollL P=32*4^Z.of_nat P-9*Z.of_nat P-20 /\ 65536*(Z.of_nat P+2)<4^Z.of_nat P.
Proof.
 split;[exact (lin3h78_wide.ap_form _ sizeR)|]. split;[exact (lin3h78_wide.toll_form _ sizeR)|exact (lin3w11_rows.size_pow _ bigP)].
Qed.
Lemma toll4 : tollL P mod 4=0.
Proof.
 destruct forms as (_ & T & _). pose proof P4 as Q. pose proof (Nat.div_mod_eq P 4) as D. rewrite Q,Nat.add_0_r in D.
 assert (X4:4^Z.of_nat P=4*4^(Z.of_nat P-1)) by (rewrite <-Z.pow_succ_r by (pose proof bigP;lia);f_equal;lia). rewrite X4 in T.
 assert (Dz:Z.of_nat P=4*Z.of_nat (P/4)) by lia. rewrite Dz in T at 2. revert T. generalize (4^(Z.of_nat P-1)) (Z.of_nat (P/4)) (tollL P). clear. intros. lia.
Qed.
Lemma dm_low : dM d<prx.
Proof. pose proof Mny as M. pose proof Band as B. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)) as X0. clear - M B X0. lia. Qed.
Lemma over_ap : APz P<prx.
Proof. destruct forms as (A & _). pose proof Band as B. clear - A B. lia. Qed.
Lemma under_toll : prx<tollL P.
Proof. destruct forms as (_ & T & S0). pose proof Band as B. clear - T S0 B. lia. Qed.
Lemma between : dM d<lin3xk6_cut.price d r x<tollL P.
Proof. exact (conj dm_low under_toll). Qed.
Lemma dur_x : lin3e665_align.durable d r x. Proof. exact (lin3i37_row.durable_marked d r x (proj1 V) (proj1 Lu) Mk). Qed.
Lemma keep_x a : lin3e716_iter.canKeep d r (S x+a) (lin3e716_iter.savedCount d r (S x) (x/2) a).
Proof. exact (lin3e766_growth.restart_visits d r i x V El Ra dur_x Mk dm_low a). Qed.
Lemma shape_n l P0 g h0 mA ws : P0=dP d -> (forall v,(v<mA)%nat -> g v=lin3e570_row.rowIn d r v) -> (m<=mA)%nat ->
 lin3w09_cut.cutsL (Pnx (dP d)) (lin3e570_ready.childClock d r) l h0 h h ws ->
 lin3xk6_cut.cutsN P0 g ((d,r)::l) h0 m mA (d,r,x) ws.
Proof.
 intros E0 Eg MA C.
 apply (lin3xk6_cut.cn_lean P0 g d r l h0 h m mA i ws E0 Eg (proj1 (proj2 R)));
  [|exact C|exact V|exact El|exact Ra|exact Lu|exact dur_x|exact J|exact MA|exact between|exact Mk].
 apply lin3w09_cut.routes_paid. intros j Hj. apply (lin3ex6u_c_h50_bridge.rect_paid d W xs _ _ R j);clear - Hj;lia.
Qed.
(* prices at the markers in front of the slot, date x (hence S x is read at saved count x/2) *)
Lemma kap0 : 0<=dkap d. Proof. rewrite Ek. exact (lin3e305_room.kap_all k i ltac:(clear - K;lia)). Qed.
Lemma lam3' : 3<=dlam d.
Proof. rewrite El. pose proof (lin3e766_growth.fifty i) as F. clear - F. lia. Qed.
Lemma marks j : (j<x/2)%nat -> valueAt d r x j<=APz P.
Proof.
 intro Hj. pose proof V as (D & _ & Cap & _). pose proof Band as Bd. destruct forms as (A & _ & B). pose proof half_x as Hx.
 assert (X0:0<4^Z.of_nat P) by (apply Z.pow_pos_nonneg;lia).
 assert (T:3*valueAt d r x (x/2-1)<=valueAt d r x (S (x/2-1))).
 { apply lin3x11_guard.third_marker;[exact D|exact kap0|exact lam3'|unfold thirdDate in *;clear - Hx;lia|].
   replace (S (x/2-1))%nat with (x/2)%nat by lia. clear - Bd X0. lia. }
 replace (S (x/2-1))%nat with (x/2)%nat in T by lia.
 pose proof (lin3e573_order.mark_order d r x j x (x/2-1) D Cap ltac:(clear - Hj Hx;unfold thirdDate;lia) ltac:(clear - Hx;rewrite Hx;unfold thirdDate;lia) (le_n _) ltac:(clear - Hj;lia)) as O.
 clear - O T Bd A B. lia.
Qed.
Lemma sum_date a : (a<=m-S x)%nat -> (S x+a+(m-(S x+a))=m)%nat. Proof. pose proof J as Jm. clear - Jm. lia. Qed.
Lemma pos_m : (0<wideMarker d r m)%nat.
Proof. apply lin3i43_root.pos_wide;[pose proof J as Jm;clear - Jm;unfold thirdDate in *;lia|exact Zero]. Qed.
Lemma pos_all a : (a<=m-S x)%nat -> (0<wideMarker d r (S x+a))%nat.
Proof.
 intro Le. destruct (keep_x a) as (_ & _ & Fo & _). pose proof V as (D & _ & Cap & _).
 pose proof (proj2 (lin3e663_drift.drift d r (S x+a) i (m-(S x+a)) D Cap El Fo)) as I0.
 rewrite (sum_date a Le) in I0. pose proof pos_m as Pm. clear - I0 Pm. lia.
Qed.
Theorem layers : lin3v13_scan.guardsV d r (S x) (x/2) (S (m-S x)).
Proof.
 intros a Ja. cbv zeta. pose proof V as (D & _ & Cap & _).
 split;[exact (pos_all a ltac:(clear - Ja;lia))|]. split;[exact (keep_x a)|]. split.
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + rewrite Nat.add_0_r. apply lin3e725_tag.tags_before;[exact Pl|rewrite half_x;unfold thirdDate;clear;lia|exact marks].
   + rewrite Nat.add_succ_r. exact (lin3e725_tag.emitted_tags d r (S x+a) Pl).
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (keep_x 0) as (_ & Fit & _). cbn [lin3e716_iter.savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,lin3e664_head.pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker d r (S x)) (x/2)) as [Lt|Ge];[left;exact Lt|right].
     split;[apply Nat.le_antisymm;assumption|exact Y].
   + left. left. destruct (keep_x a) as (_ & _ & Fo & _).
     pose proof (proj2 (lin3e663_drift.next_bar d r (S x+a) i D Cap El Fo)) as Dn.
     pose proof (lin3xe5_cut.retreat_two i) as R2. pose proof (pos_all (S a) ltac:(clear - Ja;lia)) as Z0.
     rewrite (Nat.add_succ_r (S x) a) in Z0 |- *. clear - Dn Z0 R2. lia.
Qed.
Lemma saved_m : lin3e716_iter.savedCount d r (S x) (x/2) (S m-S x)=wideMarker d r m.
Proof.
 pose proof J as Jm. replace (S m-S x)%nat with (S (m-S x)) by (clear - Jm;lia). cbn [lin3e716_iter.savedCount]. f_equal. clear - Jm. lia.
Qed.
(* the guard of the leaned row, entry front of residue 3 other than FV after the saved gaps (any FE or F1 front) *)
Theorem lean_guard2 mg (fr:lin3f27_link.front) lo hi : 1<=mg<=1073000000 ->
 (Pnx P+39<=lo)%nat -> (hi+rowGrow d r (S x) (S m)+4<=limit P)%nat ->
 lin3x11_rowm.rowGuardM mg d r (S x) (x/2) (S m) (fr,3%nat) lo hi.
Proof.
 intros Mg Lo Hi. pose proof J as Jm.
 destruct (lin3i43_lean.lean_any d r k i (S x) K I Ep El Ek Pl Ra ltac:(pose proof Ub as U0;clear - U0;lia)) as (_ & HA & HB & HC).
 assert (P128:(128<=P)%nat) by (pose proof bigP as B;clear - B;lia).
 unfold lin3x11_rowm.rowGuardM. cbv zeta. rewrite saved_m. pose proof pos_m as Pm.
 replace (S m-S x)%nat with (S (m-S x)) by (clear - Jm;lia).
 split;[unfold lin3f10_guard.rOK;clear - Mg;lia|]. split;[unfold lin3f10_guard.rOK;clear - Mg;lia|].
 split;[exact P128|]. split;[intros _;exact (conj P128 (conj Lu (conj HA (conj HB HC))))|]. split;[exact layers|].
 split;[exact (lin3e725_tag.emitted_tags d r m Pl)|].
 destruct (wideMarker d r m) as [|w];[exfalso;clear - Pm;lia|].
 split;[destruct fr;cbn;auto|]. split;[intros _;destruct fr;cbn;split;try reflexivity;discriminate|].
 split;[exact Lo|]. clear - Hi. lia.
Qed.
(* what the visit leaves is the shape lin3x29_debris reads *)
Lemma gap_facts : (p4 (Pnx P)<=Z.of_N (lin3e566_stream.rowGap d r h)<=64*p4 (Pnx P)) /\ Z.of_N (lin3e566_stream.rowGap d r h) mod 4=3 /\ lin3xk6_cut.slotGap d r x=lin3e566_stream.rowGap d r h.
Proof.
 destruct (lin3i12_rows.none_bottom d r h sizeA P4 lam2 early) as [E [B C]].
 split;[exact B|]. split;[exact (proj1 (lin3x11_debok.rN3 _) C)|]. unfold lin3xk6_cut.slotGap. rewrite E. reflexivity.
Qed.
Theorem fall_two : lin3e716_rear.fall d prx=(P-1)%nat.
Proof.
 unfold lin3e716_rear.fall. rewrite lin3e108_end.UKg_C.
 change (lin3d25_window.UoN P+lin3s6_kd.KdC P) with (tollL P).
 destruct forms as (Af & Tf & Sz). pose proof bigP as B. pose proof Cls as Hu. pose proof Band as Bd.
 apply lin3e678_scale.scale_at. unfold lin3e678_range.startBand. rewrite lin3s7_blk.LpN_S.
 pose proof (lin3e35_hcr.pow4_L (P-1)) as G. replace (S (P-1)) with P in G by (clear - B;lia).
 revert Tf Hu G Sz B Bd. generalize prx (tollL P) (4^Z.of_nat P) (lin3b1_jump.LpN (P-1)) (lin3e15_ucls.ub (dcl d)) (lin3e15_cross.uD (dcl d)) P.
 clear. intros. lia.
Qed.
Theorem two_debris : lin3xk6_link.leanShape d r x.
Proof.
 destruct gap_facts as ((G1 & G2) & Gm & Eg). pose proof over_ap as Oa. pose proof under_toll as Ut. pose proof Band as Bd.
 destruct forms as (Af & Tf & Sz). pose proof toll4 as T4. pose proof bigP as B.
 assert (X4:prx mod 4=3) by (apply lin3e725_tag.plain_digit;[exact Pl|rewrite half_x;unfold thirdDate;clear;lia]).
 assert (E4:p4 P=4^Z.of_nat P) by apply p4_eq.
 assert (Mo:256*p4 P<=p4 (Pnx P)).
 { rewrite !p4_eq. change 256 with (4^4). rewrite <-Z.pow_add_r by (clear;lia). apply Z.pow_le_mono_r;[clear;lia|unfold Pnx;clear;lia]. }
 set (G:=lin3e566_stream.rowGap d r h) in *.
 set (A:=lin3x11_debok.gapA P prx). set (Y:=Z.to_N (Z.of_N G-4*(tollL P-prx)-12)).
 assert (Yv:Z.of_N Y=Z.of_N G-4*(tollL P-prx)-12).
 { apply Z2N.id. revert Oa Ut G1 Af Tf E4 Mo B Sz. generalize prx (tollL P) (APz P) (Z.of_N G) (p4 (Pnx P)) (p4 P) (4^Z.of_nat P) P. clear. intros. lia. }
 assert (Av:Z.of_N A=3*(tollL P-prx)+12).
 { unfold A,lin3x11_debok.gapA. apply Z2N.id. clear - Ut. lia. }
 exists A,Y. split;[|split].
 - unfold lin3x29_debris.leanOK. split;[|rewrite Yv,Av;split].
   + apply (proj2 (lin3x11_debok.rN3 _)). rewrite Av. clear - T4 X4. revert T4 X4. generalize (tollL P) prx. intros. lia.
   + revert Oa Ut Af Tf E4 Mo B Sz. generalize prx (tollL P) (APz P) (p4 (Pnx P)) (p4 P) (4^Z.of_nat P) P. clear. intros. lia.
   + revert Oa Ut G1 G2 Af Tf E4 Mo B Sz. generalize prx (tollL P) (APz P) (Z.of_N G) (p4 (Pnx P)) (p4 P) (4^Z.of_nat P) P. clear. intros. lia.
 - apply (proj2 (lin3x11_debok.rN3 _)). rewrite Yv. clear - T4 X4 Gm. revert T4 X4 Gm. generalize (tollL P) prx (Z.of_N G). intros. lia.
 - intro T. unfold lin3xk6_cut.leanTail,lin3xk6_cut.price,lin3e766_turn.spareRear. rewrite Eg. fold G.
   rewrite (proj2 (Z.leb_gt _ _) Oa),fall_two.
   unfold lin3e766_lean.slotChild,lin3e108_l1.leanRuns,lin3e108_l1.leanGs.
   replace (P-(P-1)-1)%nat with 0%nat by (clear - B;lia). unfold lin3x29_debris.leanRear,A,Y,lin3x11_debok.gapA.
   change (map (fun b=>(b-2)%N) (rev (lin3e24_law.frB (P-1) 0))) with (@nil N). cbn [List.app trailRuns runsA].
   replace (Z.to_N (3*(tollL P-prx)+14)-2)%N with (Z.to_N (3*(tollL P-prx)+12)) by (clear - Ut;lia).
   replace (N.of_nat (6*lin3k_phi.Lp (P-1))) with (lin3e525_tick.sixGap (P-1)) by (unfold lin3e525_tick.sixGap;pose proof (lin3e57_fun.LpF_nat (P-1));lia).
   reflexivity.
Qed.
End Two.

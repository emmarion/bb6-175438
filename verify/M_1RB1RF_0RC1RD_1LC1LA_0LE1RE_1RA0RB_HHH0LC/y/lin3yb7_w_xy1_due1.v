(* lin3yb7_w_xy1_due1 (stage lin3xy1), written by work/lin3xy1/gen.py: shape_u, spent_free of lin3xf4_two and lin3xs6_z_xf4_two. The marker bound of the row's rectangle is K0 with 7+4h+q <= 2 K0 (before: 5+2h, one marker more than a row at slot 0 or 1 ever has). Proofs of the source otherwise unchanged. *)
From L3 Require lin3yb7_ready lin3yb7_cut.
From L3 Require lin3xf4_cut lin3xf4_slot lin3e774_inside lin3e774_residue lin3e774_land lin3e772_index lin3e772_rich lin3e38_sz lin3xe5_cut lin3xs6_z_xe5_cut lin3x12_guard lin3xs6_z_x12_guard lin3w10_size lin3xs6_z_w10_size lin3w08_guard lin3f10_guard lin3xs6_z_f10_guard lin3i41_prices lin3e767_fund lin3e729_caller lin3x04_spent lin3e669_align lin3xe5_cut lin3xs6_z_xe5_cut lin3e579_speed lin3e42_fast.
From L3 Require lin3e105_skel lin3e20_zone lin3e227_upper lin3e27_geo lin3e288_reserve lin3e302_pure lin3e304_many lin3e305_room lin3e318_three lin3e35_kap lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e40_x lin3e41_tow lin3e549_gate lin3e555_order lin3e565_seed lin3e566_stream lin3e570_block lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e659_bound lin3e664_prefix lin3e669_align lin3e672_lean lin3e695_drop lin3e695_turn lin3e707_token lin3e714_train lin3xs6_z_e714_train lin3e722_price lin3e725_tag lin3e735_plain lin3e93_sweep lin3e9_inv lin3e9_unit lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f54_fee lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h68_price lin3h70_third lin3i12_rows lin3i27_rect lin3i37_row lin3i38_kept lin3i38_root lin3i42_link lin3xs6_z_i42_link lin3i43_cut lin3xs6_z_i43_cut lin3i43_lean lin3i43_rows lin3xs6_z_i43_rows lin3v11_tie lin3xs6_z_v11_tie lin3v15_empty lin3xs6_z_v15_empty lin3w09_cut lin3w18_low lin3xs6_z_w18_low lin3w36_row lin3xs6_z_w36_row lin3x17_row lin3ex6u_c_h50_bridge lin3ex6u_c_i37_row lin3x92_cap lin3x92_scan lin3xs6_z_x92_scan lin3xb1_again lin3xb7_cut lin3xb7_link lin3xs6_z_xb7_link.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h30_ladder lin3e549_gate lin3e39_inst lin3e20_zone lin3e9_inv lin3e302_pure lin3e27_geo lin3h17_e546_gate lin3h22_values lin3e227_upper.
From L3 Require Import lin3e302_pure lin3e38_lvl lin3h32_line.
From L3 Require Import lin3h36_four.
From L3 Require Import lin3i27_rect.
From L3 Require Import lin3xf4_two.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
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
Local Notation rowGuardG := lin3xs6_z_i42_link.rowGuardG.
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
Lemma toll11 P : lin3e42_fast.RegA P -> tollL P<=11*4^Z.of_nat P. Proof. exact (lin3x04_spent.toll_eleven P). Qed.
Section Two.
Variables (k i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h m jT K0:nat).
Local Notation r := (xs 0%nat).
Local Notation x := (thirdDate h+1)%nat.
Local Notation P := (dP d).
Hypothesis K : (7<=k)%nat.
Hypothesis I : (i<=k)%nat.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis R : rowRect d W xs (8+4*h+1) K0.
Hypothesis HK0 : (8+4*h<=2*K0)%nat.
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Lu : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Mny : 4*dM d<=4^Z.of_nat (dP d).
Hypothesis Age : (S (dh d)<=lin3e579_speed.speed i*(x-x/2))%nat.
Hypothesis Ub : lin3yb7_ready.dateOK k i x.
Hypothesis J : (S x<m)%nat.
Hypothesis Edge : 15*lin3e772_index.chargeAt P (rowPrice d r x)<=352*4^Z.of_nat P.
Hypothesis Mid : lin3e774_residue.middle P (rowPrice d r x) -> lin3e774_land.good P (dh d) (lin3e774_residue.startT P (rowPrice d r x)).
Hypothesis Cap : rowPrice d r x<=APz P.
Hypothesis Low : rowPrice d r x<tollL P.
Hypothesis Tl : tollL P<=rowPrice d r (S x).
Hypothesis Tw : (jT+1<=S x/2)%nat /\ tollL P<=valueAt d r (S x) jT.
Hypothesis Zero : valueAt d r m 0<=APz P.
Lemma even_x : (x mod 2=0)%nat.
Proof. unfold thirdDate. replace (9+4*h+1)%nat with (0+(5+2*h)*2)%nat by lia. rewrite Nat.Div0.mod_add. reflexivity. Qed.
Lemma V : viable d r. Proof. exact (lin3ex6u_c_i37_row.rect_viable d W xs _ _ R). Qed.
Lemma Mk : lin3e695_turn.markedFrom d r x. Proof. exact (lin3i37_row.marked_age d r x i (proj1 V) Co El Age). Qed.
Lemma x9 : (9<=x)%nat. Proof. unfold thirdDate. lia. Qed.
Lemma Hr : (dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0.
Proof. pose proof (proj2 (proj2 Co)) as H. unfold lin3e573_order.capital,lin3e27_geo.vL in H. rewrite Z.add_comm. exact H. Qed.
Lemma Mk1 : lin3e695_turn.markedFrom d r (S x). Proof. exact (lin3xf4_cut.marked_even d r x even_x Mk). Qed.
Lemma P4 : (dP d mod 4=0)%nat. Proof. rewrite Ep. apply lin3i43_rows.pl_mod. Qed.
Lemma Rs y : (dlam d*y+dkap d) mod 4=3. Proof. rewrite El,Ek. exact (lin3e735_plain.tier_residue k i K y). Qed.
Lemma Pl : lin3e725_tag.plainRow d r. Proof. exact (conj V (conj P4 Rs)). Qed.
Lemma u2 : (2<=S x)%nat. Proof. unfold thirdDate. lia. Qed.
Lemma fits1 : pricesFit d r (S x) (S x/2)%nat.
Proof.
 pose proof (Nat.Div0.mul_div_le x 2) as Hx. rewrite (lin3xf4_cut.half_even x even_x). apply lin3e725_tag.tags_before;[exact Pl|pose proof x9;lia|]. intros j Hj.
 refine (Z.le_trans _ _ _ _ Cap). change (rowPrice d r x) with (valueAt d r x (x/2)).
 exact (lin3e573_order.mark_order d r x j x (x/2) (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)).
Qed.
Lemma posM : valueAt d r (S m-1) 0<=APz (dP d). Proof. replace (S m-1)%nat with m by lia. exact Zero. Qed.
Lemma fund a : (a<x)%nat -> lin3e570_row.rowFund d r a.
Proof.
 intro Ha. apply (lin3ex6u_c_h50_bridge.rect_fund d W xs _ _ R a);unfold thirdDate in Ha;[clear - Ha;lia|].
 pose proof (Nat.Div0.mul_div_le a 2) as Hd. revert HK0 Ha Hd. generalize (a/2)%nat. clear. intros. lia.
Qed.
Lemma early a : (1<=a<x)%nat -> lin3e722_price.earlyPrice (dP d) (rowPrice d r a).
Proof.
 intro Ha. destruct (lin3e570_block.price_bounds _ _ _ (fund a ltac:(clear - Ha;lia))) as [L0 U0].
 split;[exact L0|]. split;[pose proof Mny as M;clear - M U0;lia|].
 exact (lin3e725_tag.plain_digit d r a (a/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le a 2);clear - Ha H;lia)).
Qed.
Lemma lam2 : 2<=dlam d. Proof. rewrite El. apply lin3e40_w4.lamT_ge. Qed.
Lemma sizeA : lin3e42_fast.RegA P. Proof. exact (proj1 (proj2 R)). Qed.
Lemma price0 : 0<=rowPrice d r x.
Proof. exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (lin3e669_align.floor_value d r x (x/2) V ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia))). Qed.
Lemma paid_x : lin3xf4_cut.paidOnce d r x h 1.
Proof.
 pose proof sizeA as Rg. destruct (lin3i12_rows.none_bottom d r h Rg P4 lam2 (fun a Ha=>early a ltac:(clear - Ha;lia))) as [_ [[G0 _] _]].
 exists (lin3e288_reserve.hold P (lin3e566_stream.rowGap d r h) (rowPrice d r (thirdDate h))).
 split;[exact (lin3i41_prices.fields_fee d r h lam2)|]. split;[exact (conj price0 (conj Edge Mid))|]. split;[exact Low|].
 apply (lin3e772_rich.full_paid P (rowPrice d r x) _ _ Rg).
 - unfold lin3e288_reserve.rich. refine (Z.le_trans _ _ _ _ G0). unfold Pnx. rewrite !lin3e93_sweep.p4_eq.
   replace (Z.of_nat (4*P+8)) with (8+(2*Z.of_nat P+(Z.of_nat P+Z.of_nat P))) by lia. rewrite !Z.pow_add_r by lia. change (4^8) with 65536.
   assert (A:1<=4^(2*Z.of_nat P)) by (pose proof (Z.pow_pos_nonneg 4 (2*Z.of_nat P) ltac:(lia) ltac:(lia));lia).
   pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as B. revert A B. generalize (4^(2*Z.of_nat P)) (4^Z.of_nat P). clear. intros a b A B.
   assert (C:0<=b*b) by (apply Z.mul_nonneg_nonneg;lia). revert C. generalize (b*b). intros c C. nia.
 - exact (proj1 (lin3e570_block.price_bounds _ _ _ (fund (thirdDate h) ltac:(clear;lia)))).
 - pose proof Edge as E. unfold lin3e772_index.chargeAt in E. pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as B. clear - E B. lia.
Qed.
Lemma shape_u l P0 g h0 mA ws : P0=dP d -> (forall v,(v<mA)%nat -> g v=lin3e570_row.rowIn d r v) -> (m<=mA)%nat ->
 lin3w09_cut.cutsL (Pnx (dP d)) (lin3e570_ready.childClock d r) l h0 h h ws ->
 lin3xf4_cut.cutsU P0 g ((d,r)::l) h0 m mA ((d,r,S x,m,lin3xf4_cut.spentOf d r x)::ws).
Proof.
 intros E0 Eg MA C. destruct (lin3i37_row.turn_atoms d r (S x) i V Ra El Lu Mk1 Tl) as (Fi & Fo & Du1 & _).
 pose proof (lin3i37_row.durable_marked d r x (proj1 V) (proj1 Lu) Mk) as Du.
 apply (lin3xf4_cut.cu_spent P0 g d r l h0 h m mA i 1 ws E0 Eg (proj1 (proj2 R)));
  [|exact C|clear;lia|intros v Hv;apply fund;clear - Hv;lia|exact V|exact El|exact Ra|exact Lu|exact Hr|exact Du|exact Du1|exact even_x|exact J|exact MA|exact paid_x|exact Tl|exact Fi|exact Fo|exact Mk].
 apply lin3w09_cut.routes_paid. intros j Hj. apply (lin3ex6u_c_h50_bridge.rect_paid d W xs _ _ R j);clear - Hj HK0;lia.
Qed.
Lemma slot_u : botOKG P (FE,3%nat) (lin3xf4_cut.spentOf d r x).
Proof.
 replace x with (S (thirdDate h)) by lia. apply (lin3xf4_slot.spent_slot d r h Pl sizeA lam2).
 - intros a Ha. apply early. lia.
 - replace (S (thirdDate h)) with x by lia. split;[exact price0|]. pose proof (toll11 P sizeA) as T. pose proof Low as L. clear - T L. lia.
Qed.
Theorem spent_free mg fr : 1<=mg<=mg -> lin3xs6_z_x12_guard.freeG mg d r (S x) (S m) (lin3xf4_cut.spentOf d r x) (fr,3%nat) (F1,3%nat).
Proof.
 intros Mg lo hi Lo Hi.
 assert (A:lin3xs6_z_f10_guard.rOK mg /\ lin3xs6_z_f10_guard.rOK (mg+1)) by (unfold lin3xs6_z_f10_guard.rOK;clear - Mg;lia).
 assert (UM:(S x<S m)%nat) by (clear - J;lia).
 split.
 - apply (lin3xs6_z_w10_size.mg_free 1 mg);[exact (proj1 A)|exact (proj2 A)|first [assumption|lia]|]. destruct (lin3xs6_z_i43_rows.rOKn 1 ltac:(lia)) as (R0 & R1).
   eapply (lin3yb7_cut.cut_guard_lean d r i (S x) (S m) jT);first [exact V|exact P4|exact Rs|exact El|exact Ra|exact Lu|exact Mk1|exact Tl|exact fits1|exact u2|exact UM|exact posM|exact Tw|exact K|exact I|exact Ep|exact R0|exact R1|exact slot_u|(clear -Lo;lia)|idtac].
   + exact (lin3yb7_ready.date_lean d r k i (S x) K I Ep El Ek Pl Ra (lin3yb7_ready.date_up k i x (S x) (le_S _ _ (le_n _)) Ub)).
   + clear - Hi. lia.
 - unfold rowFrontG. destruct (lin3e767_fund.phase_one d r x) as [].
   + unfold lin3e565_tail.thirdLength,thirdDate. pose proof (Nat.div_mod (9+4*h+1-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (9+4*h+1-9) 4 ltac:(lia)). lia.
   + unfold lin3xf4_cut.spentOf. rewrite lin3i49_form.ret_cut by lia. rewrite (lin3i41_prices.fields_fee d r h lam2). reflexivity.
Qed.
End Two.

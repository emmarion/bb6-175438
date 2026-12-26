(* lin3xt3_ltwo (written by work/lin3xt3/gen_line.py): ONE ROW CROSSED AT ITS FIRST DATE x=thirdDate h+q, q = 0 or 2 (1 or 3 mod 4), price at most AP, PAID AT S x, on a price rectangle: shape_x, cross_free *)
From L3 Require lin3xb7_cut lin3xt3_lcut lin3e105_skel lin3v18_second lin3v18_slot lin3v15_empty lin3w18_low lin3i12_rows lin3e714_train lin3f54_fee lin3e566_stream lin3w36_row lin3e695_turn lin3e288_reserve.

From L3 Require lin3xf4_cut lin3xf4_slot lin3e774_inside lin3e774_residue lin3e774_land lin3e772_index lin3e772_rich lin3e38_sz lin3xe5_cut lin3x12_guard lin3w10_size lin3w08_guard lin3f10_guard lin3i41_prices lin3e767_fund lin3e729_caller lin3x04_spent lin3e669_align lin3xe5_cut lin3e579_speed lin3e42_fast.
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
Lemma toll11 P : lin3e42_fast.RegA P -> tollL P<=11*4^Z.of_nat P. Proof. exact (lin3x04_spent.toll_eleven P). Qed.
Section Two.
Variables (k i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q m jT:nat).
Local Notation r := (xs 0%nat).
Local Notation x := (thirdDate h+q)%nat.
Local Notation P := (dP d).
Hypothesis K : (7<=k)%nat.
Hypothesis I : (i<=k)%nat.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis Q : q=0%nat \/ q=2%nat.
Hypothesis R : rowRect d W xs (8+4*h+q) (5+2*h).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Lu : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Mny : 4*dM d<=4^Z.of_nat (dP d).
Hypothesis Age : (S (dh d)<=lin3e579_speed.speed i*(x-x/2))%nat.
Hypothesis Ub : (2*(8*k+64+8*i)<=x)%nat.
Hypothesis J : (S x<m)%nat.
Hypothesis Cap : rowPrice d r x<=APz P.
Hypothesis Tl : tollL P<=rowPrice d r (S x).
Hypothesis Tw : (jT+1<=S x/2)%nat /\ tollL P<=valueAt d r (S x) jT.
Hypothesis Zero : valueAt d r m 0<=APz P.
Lemma odd_x : (x mod 2=1)%nat.
Proof. unfold thirdDate. destruct Q as [->| ->];[replace (9+4*h+0)%nat with (1+(4+2*h)*2)%nat by lia|replace (9+4*h+2)%nat with (1+(5+2*h)*2)%nat by lia];rewrite Nat.Div0.mod_add;reflexivity. Qed.
Lemma V : viable d r. Proof. exact (lin3ex6u_c_i37_row.rect_viable d W xs _ _ R). Qed.
Lemma Mk : lin3e695_turn.markedFrom d r x. Proof. exact (lin3i37_row.marked_age d r x i (proj1 V) Co El Age). Qed.
Lemma x9 : (9<=x)%nat. Proof. unfold thirdDate. lia. Qed.
Lemma Hr : (dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0.
Proof. pose proof (proj2 (proj2 Co)) as H. unfold lin3e573_order.capital,lin3e27_geo.vL in H. rewrite Z.add_comm. exact H. Qed.
Lemma Mk1 : lin3e695_turn.markedFrom d r (S x). Proof. exact (lin3e695_turn.marked_later d r (S x) (proj1 V) Hr (lin3w18_low.aligned_next d r x (proj1 V) ltac:(pose proof x9;lia) odd_x Mk)). Qed.
Lemma P4 : (dP d mod 4=0)%nat. Proof. rewrite Ep. apply lin3i43_rows.pl_mod. Qed.
Lemma Rs y : (dlam d*y+dkap d) mod 4=3. Proof. rewrite El,Ek. exact (lin3e735_plain.tier_residue k i K y). Qed.
Lemma Pl : lin3e725_tag.plainRow d r. Proof. exact (conj V (conj P4 Rs)). Qed.
Lemma u2 : (2<=S x)%nat. Proof. unfold thirdDate. lia. Qed.
Lemma fits1 : pricesFit d r (S x) (S x/2)%nat.
Proof.
 pose proof (Nat.Div0.mul_div_le x 2) as Hx. rewrite (lin3w18_low.half_odd x odd_x). apply lin3e725_tag.tags_before;[exact Pl|pose proof x9;lia|]. intros j Hj.
 refine (Z.le_trans _ _ _ _ Cap). change (rowPrice d r x) with (valueAt d r x (x/2)).
 exact (lin3e573_order.mark_order d r x j x (x/2) (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)).
Qed.
Lemma posM : valueAt d r (S m-1) 0<=APz (dP d). Proof. replace (S m-1)%nat with m by lia. exact Zero. Qed.
Lemma fund a : (a<x)%nat -> lin3e570_row.rowFund d r a.
Proof.
 intro Ha. apply (lin3ex6u_c_h50_bridge.rect_fund d W xs _ _ R a);unfold thirdDate in Ha;[clear - Ha;lia|].
 apply (Nat.le_trans _ ((1+(5+2*h)*2)/2));[apply Nat.Div0.div_le_mono;clear - Ha Q;lia|]. rewrite Nat.div_add by discriminate. clear. change (1/2)%nat with 0%nat. lia.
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
Lemma first1 : lin3v18_second.layerOK d r (S x) (x/2).
Proof.
 pose proof (lin3xe5_cut.first_cut1 d r (S x) m jT P4 Ra u2 J Tw) as F. rewrite (lin3w18_low.half_odd x odd_x) in F. exact F.
Qed.
Lemma shape_x l P0 g h0 mA ws : P0=dP d -> (forall v,(v<mA)%nat -> g v=lin3e570_row.rowIn d r v) -> (m<=mA)%nat ->
 lin3w09_cut.cutsL (Pnx (dP d)) (lin3e570_ready.childClock d r) l h0 h h ws ->
 lin3xb7_cut.cutsX P0 g ((d,r)::l) h0 m mA ((d,r,S x,m,lin3w36_row.crossOf d r x)::ws).
Proof.
 intros E0 Eg MA C. destruct (lin3i37_row.turn_atoms d r (S x) i V Ra El Lu Mk1 Tl) as (_ & Fo & Du1 & _).
 pose proof (lin3i37_row.durable_marked d r x (proj1 V) (proj1 Lu) Mk) as Du.
 apply (lin3xb7_cut.cx_cross P0 g d r l h0 h m mA i q ws E0 Eg (proj1 (proj2 R)));
  [|exact C|clear - Q;lia|intros v Hv;apply fund;clear - Hv;lia|exact V|exact El|exact Ra|exact Lu|exact Hr|exact Du|exact Du1|exact odd_x|exact J|exact MA|exact Cap|exact first1|exact Fo|exact Mk].
 apply lin3w09_cut.routes_paid. intros j Hj. apply (lin3ex6u_c_h50_bridge.rect_paid d W xs _ _ R j);clear - Hj;lia.
Qed.
Lemma slot_x : botOKG P (FE,3%nat) (lin3w36_row.crossOf d r x) /\ lin3i42_link.botG (FE,3%nat) (lin3w36_row.crossOf d r x)=(lin3xt3_lcut.dueFront q,3%nat).
Proof.
 pose proof sizeA as Rg. pose proof (conj price0 Cap) as Yb. destruct Q as [Eq|Eq].
 - destruct (lin3i12_rows.none_bottom d r h Rg P4 lam2 (fun a Ha=>early a ltac:(clear - Ha;lia))) as [F T]. rewrite Eq in *.
   assert (E0:(thirdDate h+0)%nat=thirdDate h) by (clear;lia). rewrite E0 in *.
   pose proof (proj1 (proj1 Rg)) as Sz. pose proof (lin3e714_train.big_price (dP d) ltac:(clear - Sz;lia)) as Bp. pose proof (lin3f54_fee.next_scale (dP d)) as S4.
   unfold lin3w36_row.crossOf. rewrite F. destruct T as [[G0 G1] Gr]. set (G:=lin3e566_stream.rowGap d r h) in *.
   assert (Lo:64*lin3e93_sweep.p4 (dP d)+4<=Z.of_N G) by (clear - G0 S4 Bp;lia).
   destruct (lin3v15_empty.hold_cap (dP d) G _ (proj1 Rg) Lo Yb) as [_ [K0 K1]].
   pose proof (lin3v15_empty.hold_res (dP d) G _ (proj1 Rg) Lo Yb) as Kr.
   assert (Rr:lin3e105_skel.rN (lin3e288_reserve.hold (dP d) G (rowPrice d r (thirdDate h)))=3%nat) by (unfold lin3e105_skel.rN in *;rewrite Kr;exact Gr).
   split;[|cbn [lin3i42_link.botG fst snd];rewrite Rr;reflexivity].
   cbn [lin3i42_link.botOKG fst snd]. split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|].
   unfold lin3i42_link.feeRange. clear - K0 K1 G0 G1 S4 Bp. lia.
 - pose proof (lin3v18_slot.cross_word d r h Rg P4 lam2 (rowPrice d r x) ltac:(intros a Ha;apply early;rewrite Eq;exact Ha) Yb) as H.
   unfold lin3w36_row.crossOf. rewrite Eq in H |- *. destruct (lin3e729_caller.returnFields d r (thirdDate h+2)) as [[[nn G] a] b]. exact H.
Qed.
Theorem cross_free mg fr : 1<=mg<=1073000000 -> lin3x12_guard.freeG mg d r (S x) (S m) (lin3w36_row.crossOf d r x) (fr,3%nat) (lin3xt3_lcut.dueFront q,3%nat).
Proof.
 intros Mg lo hi Lo Hi.
 assert (A:lin3f10_guard.rOK mg /\ lin3f10_guard.rOK (mg+1)) by (unfold lin3f10_guard.rOK;clear - Mg;lia).
 assert (UM:(S x<S m)%nat) by (clear - J;lia).
 split.
 - apply (lin3w10_size.mg_free 1 mg);[exact (proj1 A)|exact (proj2 A)|]. destruct (lin3i43_rows.rOKn 1 ltac:(lia)) as (R0 & R1).
   eapply (lin3xe5_cut.cut_guard1 d r i (S x) (S m) jT);first [exact V|exact P4|exact Rs|exact El|exact Ra|exact Lu|exact Mk1|exact Tl|exact fits1|exact u2|exact UM|exact posM|exact Tw|exact K|exact I|exact Ep|exact Ek|exact R0|exact R1|exact (proj1 slot_x)|exact Lo|idtac].
   + clear - Ub. lia.
   + clear - Hi. lia.
 - unfold rowFrontG. destruct (S m-S x)%nat as [|t] eqn:Et;[exfalso;clear - Et UM;lia|]. exact (proj2 slot_x).
Qed.
End Two.

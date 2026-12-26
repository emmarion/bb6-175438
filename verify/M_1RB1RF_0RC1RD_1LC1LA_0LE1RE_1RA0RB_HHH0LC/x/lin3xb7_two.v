From L3 Require lin3e105_skel lin3e20_zone lin3e227_upper lin3e27_geo lin3e288_reserve lin3e302_pure lin3e304_many lin3e305_room lin3e318_three lin3e35_kap lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e40_x lin3e41_tow lin3e549_gate lin3e555_order lin3e565_seed lin3e566_stream lin3e570_block lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e659_bound lin3e664_prefix lin3e669_align lin3e672_lean lin3e695_drop lin3e695_turn lin3e707_token lin3e714_train lin3e722_price lin3e725_tag lin3e735_plain lin3e93_sweep lin3e9_inv lin3e9_unit lin3f27_fold lin3f27_link lin3f54_fee lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h68_price lin3h70_third lin3i12_rows lin3i27_rect lin3i37_row lin3i38_kept lin3i38_root lin3i42_link lin3i43_cut lin3i43_lean lin3i43_rows lin3v11_tie lin3v15_empty lin3w09_cut lin3w18_low lin3w36_row lin3x17_row lin3x34_c_h50_bridge lin3x34_c_i37_row lin3x92_cap lin3x92_scan lin3xb1_again lin3xb7_cut lin3xb7_link.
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
Section Two.
Variables (k i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h m jT:nat).
Local Notation r := (xs 0%nat).
Local Notation x := (thirdDate h).
Local Notation P := (dP d).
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
Hypothesis Cap : lin3e570_row.rowPrice d r x<=APz (dP d).
Hypothesis Tl : tollL (dP d)<=lin3e570_row.rowPrice d r (S x).
Hypothesis Tw : (jT+2<=S x/2)%nat /\ tollL (dP d)<=valueAt d r (S x) jT.
Hypothesis Zero : valueAt d r m 0<=APz (dP d).
Hypothesis Top : tollL (dP d)<=valueAt d r (S m) 0<=64*lin3e93_sweep.p4 (dP d).
Lemma odd_x : (x mod 2=1)%nat.
Proof. unfold thirdDate. replace (9+4*h)%nat with (1+(4+2*h)*2)%nat by lia. rewrite Nat.Div0.mod_add. reflexivity. Qed.
Lemma V : viable d r. Proof. exact (lin3x34_c_i37_row.rect_viable d W xs _ _ R). Qed.
Lemma Mk : lin3e695_turn.markedFrom d r x. Proof. exact (lin3i37_row.marked_age d r x i (proj1 V) Co El Age). Qed.
Lemma x9 : (9<=x)%nat. Proof. unfold thirdDate. lia. Qed.
Lemma Hr : (dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0.
Proof. pose proof (proj2 (proj2 Co)) as H. unfold lin3e573_order.capital,lin3e27_geo.vL in H. rewrite Z.add_comm. exact H. Qed.
Lemma Mk1 : lin3e695_turn.markedFrom d r (S x).
Proof. exact (lin3e695_turn.marked_later d r (S x) (proj1 V) Hr (lin3w18_low.aligned_next d r x (proj1 V) ltac:(pose proof x9;lia) odd_x Mk)). Qed.
Lemma P4 : (dP d mod 4=0)%nat. Proof. rewrite Ep. apply lin3i43_rows.pl_mod. Qed.
Lemma Rs y : (dlam d*y+dkap d) mod 4=3. Proof. rewrite El,Ek. exact (lin3e735_plain.tier_residue k i K y). Qed.
Lemma Pl : lin3e725_tag.plainRow d r. Proof. exact (conj V (conj P4 Rs)). Qed.
Lemma u2 : (2<=S x)%nat. Proof. unfold thirdDate. lia. Qed.
Lemma first1 : (wideMarker d r (S x)+2<=S x/2)%nat.
Proof. exact (lin3i43_cut.first_cut d r (S x) m jT P4 Ra u2 J Tw). Qed.
Lemma fits1 : pricesFit d r (S x) (S x/2)%nat.
Proof.
 pose proof (Nat.Div0.mul_div_le x 2) as Hx. rewrite (lin3w18_low.half_odd x odd_x). apply lin3e725_tag.tags_before;[exact Pl|pose proof x9;lia|]. intros j Hj.
 refine (Z.le_trans _ _ _ _ Cap). change (lin3e570_row.rowPrice d r x) with (lin3e573_order.valueAt d r x (x/2)).
 exact (lin3e573_order.mark_order d r x j x (x/2) (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)).
Qed.
Lemma posM : valueAt d r (S m-1) 0<=APz (dP d). Proof. replace (S m-1)%nat with m by lia. exact Zero. Qed.
Lemma cut_shape l P0 g h0 mA ws : P0=dP d -> (forall v,(v<mA)%nat -> g v=lin3e570_row.rowIn d r v) -> (m<=mA)%nat ->
 lin3w09_cut.cutsL (Pnx (dP d)) (lin3e570_ready.childClock d r) l h0 h h ws ->
 lin3xb7_cut.cutsX P0 g ((d,r)::l) h0 m mA ((d,r,S x,m,lin3w36_row.crossOf d r x)::ws).
Proof.
 intros E0 Eg MA C. destruct (lin3i37_row.turn_atoms d r (S x) i V Ra El Lu Mk1 Tl) as (_ & Fo & Du1 & _).
 pose proof (lin3i37_row.durable_marked d r x (proj1 V) (proj1 Lu) Mk) as Du.
 pose proof (lin3xb7_cut.cx_cross P0 g d r l h0 h m mA i 0 ws E0 Eg (proj1 (proj2 R))) as X. rewrite Nat.add_0_r in X.
 apply X;clear X;[|exact C|clear;lia|intros v Hv;exfalso;clear - Hv;lia|exact V|exact El|exact Ra|exact Lu|exact Hr|exact Du|exact Du1|exact odd_x|exact J|exact MA|exact Cap| |exact Fo|exact Mk].
 - apply lin3w09_cut.routes_paid. intros j Hj. apply (lin3x34_c_h50_bridge.rect_paid d W xs _ _ R j);clear - Hj;lia.
 - left. rewrite <-(lin3w18_low.half_odd x odd_x). exact first1.
Qed.
Lemma again q ws X : (m<=q)%nat -> exists w T,lin3e672_lean.walks (dP d) (lin3e570_row.rowIn d r q) [] (lin3f27_fold.rowsRuns ((d,r,S x,q,lin3w36_row.crossOf d r x)::ws) X) w T /\
   lin3e20_zone.runsZ (dP d) w T=lin3f27_fold.rowsRuns (lin3i38_root.bump ((d,r,S x,q,lin3w36_row.crossOf d r x)::ws)) X.
Proof.
 intro Hq. destruct (lin3i37_row.turn_atoms d r (S x) i V Ra El Lu Mk1 Tl) as (_ & _ & Du1 & _).
 apply (lin3xb1_again.rows_again_low d r x q ws X i V El Ra Lu Hr Du1 Mk odd_x ltac:(clear - J Hq;lia)).
 left. rewrite <-(lin3w18_low.half_odd x odd_x). exact first1.
Qed.
Lemma gone : wideMarker d r (S m)=0%nat.
Proof. apply lin3x92_cap.marker_gone. destruct Ra as (_ & _ & _ & _ & AT & _). apply (Z.lt_le_trans _ _ _ AT). exact (proj1 Top). Qed.
Lemma slot_two : lin3v11_tie.botOKG2 (dP d) (FE,3%nat) (lin3w36_row.crossOf d r x) /\ lin3v11_tie.botG2 (FE,3%nat) (lin3w36_row.crossOf d r x)=(FV,3%nat).
Proof.
 assert (Fu:forall a,(a<x)%nat -> lin3e570_row.rowFund d r a).
 { intros a Ha. apply (lin3x34_c_h50_bridge.rect_fund d W xs _ _ R a);unfold thirdDate in Ha;[clear - Ha;lia|].
   apply (Nat.le_trans _ ((0+(5+2*h)*2)/2));[apply Nat.Div0.div_le_mono;clear - Ha;lia|]. rewrite Nat.div_add by discriminate. clear. change (0/2)%nat with 0%nat. lia. }
 assert (Ey:forall a,(1<=a<x)%nat -> lin3e722_price.earlyPrice (dP d) (lin3e570_row.rowPrice d r a)).
 { intros a Ha. destruct (lin3e570_block.price_bounds _ _ _ (Fu a ltac:(clear - Ha;lia))) as [L0 U0].
   split;[exact L0|]. split;[pose proof Mny as M;clear - M U0;lia|].
   exact (lin3e725_tag.plain_digit d r a (a/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le a 2);clear - Ha H;lia)). }
 assert (L2:2<=dlam d) by (rewrite El;apply lin3e40_w4.lamT_ge).
 destruct (lin3i12_rows.none_bottom d r h (proj1 (proj2 R)) P4 L2 Ey) as [F T].
 pose proof (proj1 (proj1 (proj2 R))) as Rg. pose proof (proj1 Rg) as Sz.
 pose proof (lin3e714_train.big_price (dP d) ltac:(clear - Sz;lia)) as Bp. pose proof (lin3f54_fee.next_scale (dP d)) as S4.
 assert (Y0:0<=lin3e570_row.rowPrice d r x).
 { exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (lin3e669_align.floor_value d r x (x/2) V ltac:(pose proof (Nat.Div0.mul_div_le x 2);clear - H;lia))). }
 unfold lin3w36_row.crossOf. rewrite F. destruct T as [[G0 G1] Gr]. set (G:=lin3e566_stream.rowGap d r h) in *.
 assert (Lo:64*lin3e93_sweep.p4 (dP d)+4<=Z.of_N G) by (clear - G0 S4 Bp;lia).
 destruct (lin3v15_empty.hold_cap (dP d) G _ Rg Lo (conj Y0 Cap)) as [_ [K0 K1]].
 pose proof (lin3v15_empty.hold_res (dP d) G _ Rg Lo (conj Y0 Cap)) as Kr.
 assert (Rr:lin3e105_skel.rN (lin3e288_reserve.hold (dP d) G (lin3e570_row.rowPrice d r x))=3%nat) by (unfold lin3e105_skel.rN in *;rewrite Kr;exact Gr).
 split;[|cbn [lin3v11_tie.botG2 lin3i42_link.botG fst snd];rewrite Rr;reflexivity].
 cbn [lin3v11_tie.botOKG2 lin3i42_link.botOKG fst snd]. split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|].
 unfold lin3i42_link.feeRange. clear - K0 K1 G0 G1 S4 Bp. lia.
Qed.
Theorem two_guard mg fr lo hi : 1<=mg<=20 -> fr<>FV -> (Pnx (dP d)+39<=lo)%nat -> (hi+rowGrow d r (S x) (S (S m))+3<=limit (dP d))%nat ->
 lin3xb7_link.rowGuardZ mg d r (S x) (S m) (lin3w36_row.crossOf d r x) (fr,3%nat) lo hi.
Proof.
 intros Mg Nf Lo Hi. destruct (lin3i43_rows.rOKn mg Mg) as (R0 & R1). unfold lin3xb7_link.rowGuardZ. cbv zeta.
 destruct (lin3i43_lean.lean_any d r k i (S x) K I Ep El Ek Pl Ra ltac:(clear - Ub;lia)) as (Cl & HA & HB & HC).
 assert (P128:(128<=dP d)%nat).
 { rewrite Ep. pose proof (lin3i43_lean.pl_grow k i) as G. pose proof (proj1 (lin3e707_token.large_scale k ltac:(clear - K;lia))) as B. revert G. cbn [lin3e38_lvl.PL]. unfold Pnx,PK. clear - B. lia. }
 assert (UM:(S x<S m)%nat) by (clear - J;lia).
 split;[exact R0|]. split;[exact R1|]. split;[exact P128|]. split;[exact UM|].
 split;[exact (conj P128 (conj Lu (conj HA (conj HB HC))))|].
 split;[eapply (lin3i43_cut.cut_layers d r i (S x) (S m) jT);first [exact V|exact P4|exact Rs|exact El|exact Ra|exact Lu|exact Mk1|exact Tl|exact fits1|exact u2|exact UM|exact posM|exact Tw]|].
 split;[exact (lin3i43_cut.cut_last d r (S x) (S m) jT V P4 Rs u2 UM Tw)|].
 split;[exact (lin3i43_cut.cut_positive d r (S x) (S m) jT V P4 Ra u2 UM posM Tw)|].
 split;[exact gone|]. split;[exact (proj1 Top)|].
 split.
 { intros y Hy. pose proof (proj1 (regPL k (S i) ltac:(clear - K;lia))) as Rg.
   assert (T0:0<=tollL (dP d)) by (destruct Ra as (_ & _ & _ & A0 & A1 & _);pose proof (proj1 (proj2 (proj2 (proj2 (proj1 V)))));pose proof (lin3e669_align.floor_value d r m 0 V ltac:(lia));lia).
   refine (lin3x92_scan.zero_fee d r (S x) (S m) y Pl Cl ltac:(clear - UM;lia) ltac:(clear;lia) Hy gone (proj1 Top) _). pose proof (proj2 Top) as T2. clear - T0 T2. lia. }
 split;[reflexivity|]. split;[exact Nf|]. split;[exact (proj1 slot_two)|]. exact (conj Lo Hi).
Qed.
End Two.

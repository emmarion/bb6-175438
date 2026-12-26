(* lin3xs6_z_w54_spent: lin3w54_spent WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w54_spent. *)
From L3 Require lin3e20_zone lin3e27_merge lin3e288_reserve lin3e34_tr lin3e38_lvl lin3e40_w4 lin3e41_fin lin3e41_tow lin3e42_fast lin3e565_pass lin3e565_seed lin3e565_tail lin3e566_core lin3e566_law lin3e566_stream lin3e570_block lin3e570_row lin3e570_slots lin3e572_depth lin3e572_real lin3e573_order lin3e653_start lin3e659_bound lin3e665_align lin3e669_align lin3e695_edge lin3e695_turn lin3e716_iter lin3e722_cap lin3e722_place lin3e722_price lin3e723_intro lin3e724_tok lin3e725_tag lin3e729_ready lin3e735_plain lin3e767_fund lin3e767_walk lin3e93_sweep lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3f34_rows lin3f56_lean lin3f58_keep lin3f58_third lin3f62_scale lin3h97_row lin3h97_scan lin3i42_link lin3xs6_z_i42_link lin3i49_final lin3i49_form lin3xs6_z_i49_form lin3m2_ahalf lin3r13_psi lin3v11_tierows lin3xs6_z_v11_tierows lin3w12_guards lin3xs6_z_w12_guards lin3w54_third lin3x04_gap lin3x04_spent.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e573_order lin3e659_bound lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e669_align lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e669_align lin3e93_sweep.
From L3 Require Import lin3e27_merge lin3e42_fast lin3e722_cap lin3e722_price lin3e723_intro lin3e724_tok lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e41_fin lin3e42_fast lin3e653_start lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e570_slots lin3e570_block lin3e725_tag lin3e722_price lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e20_zone lin3e27_merge lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e659_bound lin3e716_iter lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e725_tag lin3e93_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e93_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e725_tag lin3e570_block lin3e767_fund lin3e722_price.
From L3 Require Import lin3e566_stream lin3e288_reserve lin3e570_slots lin3e42_fast lin3e27_merge lin3e724_tok lin3e565_pass lin3e34_tr lin3f27_link lin3xs6_z_f27_link lin3e767_fund.
From L3 Require Import lin3w54_spent.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Notation d3 k := (lin3e41_fin.d4K k 0 0 0).
Local Notation r3 k := (lin3e566_law.thirdValue k 0).
Local Notation y3 k := (lin3e653_start.horizonY k).
Local Notation m3 k := (lin3e565_tail.thirdLength (lin3e653_start.horizonX k)).
Section Spent.
Variable k:nat.
Hypothesis K : 7<=k.
Hypothesis E : lin3w54_third.thirdSpent k.
Local Notation d := (d3 k).
Local Notation r := (r3 k).
Local Notation y := (y3 k).
Local Notation m := (m3 k).
Lemma ev : y mod 2=0.
Proof. exact (lin3w54_third.even_date k E). Qed.
Lemma halfY : S y/2=y/2.
Proof. exact (half_evenS y ev). Qed.
Theorem low_formE : lin3h97_row.rowOK d r (S y) /\ lin3h97_scan.guardsW d r (S y) (S y/2) (m-S y) /\
 lin3e725_tag.pricesFit d r m (lin3e716_iter.savedCount d r (S y) (S y/2) (m-S y)) /\
 lin3e716_iter.savedCount d r (S y) (S y/2) (m-S y)=wideMarker d r (m-1).
Proof.
 destruct E as (M4 & J & Big & Tl & Cap & Tr & Toll & H0 & Last). cbv zeta in *.
 pose proof (lin3e735_plain.plain_third k K) as Pl.
 destruct (lin3e729_ready.ready_third k _ _ K (lin3e653_start.computed_second k K) (lin3e653_start.computed_third k K) ltac:(lia)) as (V & Li & Rp & Du & Line & Mk).
 pose proof halfY as Half.
 assert (Du1:lin3e665_align.durable d r (S y)) by (intros v i Hv Hi;apply Du;[lia|rewrite <-Half;exact Hi]).
 assert (Mk1:lin3e695_turn.markedFrom d r (S y)) by (intros v i Hv Hi;apply Mk;[lia|rewrite <-Half;exact Hi]).
 pose proof (lin3f62_scale.third_clear k (S y) K ltac:(lia)) as Cl.
 destruct (lin3f56_lean.lean_triple d r (S y) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 change (dP d) with (lin3e38_lvl.PL k 3) in *.
 pose proof (proj2 (lin3e695_edge.first_iff d r (S y) V Rp) Toll) as Fi.
 pose proof (lin3e695_edge.forced_fit d r (S y) Rp Fi) as Fo.
 assert (Hf:S y/2<=S y) by (apply Nat.Div0.div_le_upper_bound;lia).
 assert (Mf:forall a,a<m-S y -> 0<wideMarker d r (S y+a) /\ wideMarker d r (S y+a)+2<=lin3e716_iter.savedCount d r (S y) (S y/2) a).
 { refine (lin3f58_keep.markers_from_last d r (S y) (m-S y) 2 V Li (lin3i49_form.retreat_two 2) Fo H0 _).
   intros _. replace (S y+(m-S y)-1) with (m-1) by lia. exact Last. }
 assert (Gd:lin3h97_scan.guardsW d r (S y) (S y/2) (m-S y)).
 { intros a A. cbv zeta. destruct (Mf a A) as (M0 & M2). split;[exact M0|].
   split;[exact (lin3e716_iter.keep_later d r (S y) (S y/2) 2 V Li Rp Du1 Hf Fi Fo Mk1 a)|]. split;[|left;exact M2].
   destruct a as [|a];cbn [lin3e716_iter.savedCount].
   - rewrite Nat.add_0_r. rewrite Half. apply lin3e725_tag.tags_before;[exact Pl|pose proof (Nat.Div0.mul_div_le y 2);lia|].
     intros j Hj.
     refine (Z.le_trans _ _ _ _ Cap). change (rowPrice d r y) with (lin3e573_order.valueAt d r y (y/2)).
     assert (Hx2:y/2<=y) by (apply Nat.Div0.div_le_upper_bound;lia).
     exact (lin3e573_order.mark_order d r y j y (y/2) (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(lia) Hx2 (le_n _) ltac:(lia)).
   - replace (S y+S a) with (S (S y+a)) by lia. exact (lin3e725_tag.emitted_tags d r (S y+a) Pl). }
 assert (Sv:lin3e716_iter.savedCount d r (S y) (S y/2) (m-S y)=wideMarker d r (m-1)).
 { destruct (m-S y) as [|t] eqn:Et;[lia|]. cbn [lin3e716_iter.savedCount]. f_equal. lia. }
 assert (L:128<=dP d) by (pose proof (proj1 (regPL k 3 ltac:(lia))) as F;change (976<=dP d) in F;lia).
 split;[exact (conj L (conj Line (conj Hp (conj Hm He))))|]. split;[exact Gd|]. split;[|exact Sv]. rewrite Sv.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. exact Tg.
Qed.
Theorem spent_okG :
 lin3i42_link.botOKG (dP d) (FE,3) (lin3f34_rows.paidFields (dP d) (rowPrice d r y) (slotFee d r y)).
Proof.
 destruct E as (M4 & J & Big & Tl & Cap & Tr & Toll & H0 & Last). cbv zeta in *.
 pose proof (lin3e735_plain.plain_third k K) as Pl.
 set (P:=dP d).
 assert (R:RegA P) by exact (regA_PL k 3 ltac:(lia)).
 pose proof (proj1 (proj2 Pl)) as D. fold P in D.
 pose proof (proj1 (proj1 R)) as L976. assert (L128:128<=P) by lia.
 assert (D4:P mod 4=0) by exact D.
 set (j:=thirdLength y).
 assert (Y:y=S (thirdDate j)).
 { unfold j,thirdLength,thirdDate. pose proof (Nat.div_mod y 4 ltac:(lia)). pose proof (Nat.div_mod (y-9) 4 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (y-9) 4 ltac:(lia)). lia. }
 assert (Y0:(0<=rowPrice d r y)%Z).
 { pose proof (proj1 Pl) as V'. pose proof (Nat.Div0.mul_div_le y 2).
   exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V'))))) (lin3e669_align.floor_value d r y (y/2) V' ltac:(lia))). }
 change (lin3e38_lvl.PL k 3) with P in Tl.
 pose proof (lin3x04_spent.toll_eleven P R) as Te.
 assert (Yb:(0<=rowPrice d r y<=11*4^Z.of_nat P)%Z) by lia.
 assert (Ym:(rowPrice d r y mod 4=3)%Z).
 { exact (lin3e725_tag.plain_digit d r y (y/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le y 2);lia)). }
 assert (Pay:forall i,1<=i<y -> lin3e722_price.earlyPrice P (rowPrice d r i)).
 { intros a I. destruct (lin3e570_block.price_bounds _ _ _ (lin3f58_third.third_funded k a K ltac:(lia))) as [L0 U0].
   pose proof (lin3f58_third.third_money k) as Mo. change (dP d) with P in Mo.
   split;[exact L0|]. split;[lia|].
   exact (lin3e725_tag.plain_digit d r a (a/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le a 2);lia)). }
 assert (H4:thirdDate j=localDate j+4) by (unfold thirdDate,localDate;lia).
 pose proof (returned_band P _ _ _ R D (Pay (S (localDate j)) ltac:(lia)) (Pay (S (S (localDate j))) ltac:(lia)) (Pay (localDate j+3) ltac:(lia))) as B.
 assert (W:priceB P (savedAt d r (thirdDate j) (rowGap d r j)) /\ residueB P (savedAt d r (thirdDate j) (rowGap d r j))=3).
 { rewrite <-(kept_gap d r j (lin3e40_w4.lamT_ge 2)).
   unfold savedAt,keptAt,feeAt,returnGap. fold P.
   change 2%N with (Z.to_N 2). rewrite <-Z2N.inj_sub by lia.
   rewrite <-Y. exact (lin3x04_spent.saved_price2 P _ _ _ R D (Pay (thirdDate j) ltac:(lia)) Yb B). }
 destruct W as (Pb & Rb).
 destruct (lin3x04_gap.gap_large2 P (rowPrice d r y) 0 R D4 L128 (conj Yb Ym) ltac:(lia)) as ((G0 & G1) & Gr).
 assert (Eg:Z.to_N (Z.of_N (slotFee d r y)-4-MRof P (rowPrice d r y))=savedAt d r (thirdDate j) (rowGap d r j)).
 { unfold slotFee. cbv zeta. fold j P. unfold savedAt,save. fold P. cbv zeta. rewrite <-Y. unfold MRof. apply f_equal.
   repeat match goal with |- context[Z.of_N ?a] => generalize (Z.of_N a) end.
   repeat match goal with |- context[Z.of_nat (cOv ?a)] => generalize (Z.of_nat (cOv a)) end.
   repeat match goal with |- context[psi ?a ?b] => generalize (psi a b) end.
   generalize (PEc (S P) (KR P) true),(128*4^Z.of_nat P*rowPrice d r y)%Z. clear. intros. lia. }
 unfold lin3f34_rows.paidFields,lin3e767_walk.spentSlot. fold P. rewrite Eg.
 cbn [lin3i42_link.botOKG].
 split;[reflexivity|]. split;[exact D4|]. split.
 - unfold lin3e722_place.priceA. split;[|exact Gr]. split.
   + rewrite p4_eq. pose proof (og_full P R) as O. cbv zeta in O.
     assert (A1:(1<=4^Z.of_nat P)%Z) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia));lia).
     revert A1 O Y0. generalize (OGc (S P) (KR P) true) (rowPrice d r y) (4^Z.of_nat P)%Z. clear. intros O1 b A A1 O Y0.
     assert (J0:(0<=(128*A+1)*b+O1)%Z) by nia.
     rewrite (Z2N.id _ J0). nia.
   + assert (Q:(64*p4 (2*P+4)<=p4 (Pnx P))%Z).
     { unfold Pnx. replace (4*P+8) with ((2*P+4)+(2*P+4)) by lia. assert (N3:3<=2*P+4) by lia. revert N3. generalize (2*P+4). intros n N3.
       rewrite !p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia.
       assert (S6:(4^3<=4^Z.of_nat n)%Z) by (apply Z.pow_le_mono_r;lia).
       change (4^3)%Z with 64%Z in S6. revert S6. generalize (4^Z.of_nat n)%Z. clear. intros. nia. }
     revert G1 Q. generalize (p4 (Pnx P)) (p4 (2*P+4)). clear. intros. lia.
 - split;[exact Pb|]. split;[exact (proj1 (proj2 R))|exact Rb].
Qed.
Theorem spent_free mg fr :
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) ->
 lin3xs6_z_w12_guards.freeAt mg (lin3f34_rows.paidRow k) (fr,3) (F1,3).
Proof.
 intros R0 R1. pose proof E as E'. destruct E' as (M4 & J & Big & Tl & Cap & Tr & Toll & H0 & Last). cbv zeta in *.
 unfold lin3f34_rows.paidRow. cbn [lin3e572_depth.desc lin3e572_real.thirdData]. rewrite (lin3i49_final.third_base k K).
 unfold lin3xs6_z_w12_guards.freeAt.
 destruct low_formE as (Ok & Gd & Pf & Sv).
 assert (Pos:0<lin3e716_iter.savedCount d r (S y) (S y/2) (m-S y)) by (rewrite Sv;exact Last).
 split.
 - intros lo hi Lo Hi.
   destruct (lin3xs6_z_i49_form.guard_form mg d r (S y) m _ fr lo hi R0 R1 J Ok Gd Pf Pos spent_okG Lo ltac:(lia)) as [G F].
   exact (proj1 (lin3xs6_z_v11_tierows.guard_2 _ _ _ _ _ _ _ _ _ G)).
 - unfold lin3v11_tierows.rowFrontG2,lin3f34_rows.paidFields,lin3e767_walk.spentSlot.
   destruct (m-S y) as [|t] eqn:Et;[lia|]. reflexivity.
Qed.
End Spent.

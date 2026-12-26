From L3 Require lin3xd7_spent lin3e735_plain lin3f57_third lin3f58_third lin3f34_rows lin3x93_wide lin3x93_slotg lin3i12_rows lin3i12_keep lin3f62_scale lin3w12_rowg lin3w48_c_w11_tests lin3w48_c_w12_level lin3w48_c_w17_two lin3w48_c_w18_two lin3w48_c_w17_rest lin3e597_fund lin3e566_law lin3e572_real lin3e729_ready lin3i48_shape lin3i49_final lin3e768_choose lin3e20_zone lin3e27_merge lin3e288_reserve lin3e34_tr lin3e38_lvl lin3e40_w4 lin3e41_fin lin3e41_tow lin3e42_fast lin3e565_pass lin3e565_seed lin3e565_tail lin3e566_core lin3e566_law lin3e566_stream lin3e570_block lin3e570_row lin3e570_slots lin3e572_depth lin3e572_real lin3e573_order lin3e653_start lin3e659_bound lin3e665_align lin3e669_align lin3e695_edge lin3e695_turn lin3e716_iter lin3e722_cap lin3e722_place lin3e722_price lin3e723_intro lin3e724_tok lin3e725_tag lin3e729_ready lin3e735_plain lin3e767_fund lin3e767_walk lin3e93_sweep lin3e9_unit lin3f10_guard lin3f27_link lin3f34_rows lin3f56_lean lin3f58_keep lin3f58_third lin3f62_scale lin3h97_row lin3h97_scan lin3i42_link lin3i49_final lin3i49_form lin3m2_ahalf lin3r13_psi lin3v11_tierows lin3w12_guards lin3w54_third lin3x04_gap lin3x04_spent lin3e437_six lin3e554_source lin3e550_first lin3e668_law lin3e671_law lin3e786_ready lin3e786_switch lin3e786_test lin3e772_index lin3e774_residue lin3f26_base lin3h95_scale lin3v18_second lin3v18_slot lin3w03_size lin3w11_rows lin3w48_c_w11_tests lin3w48_c_w17_two lin3w48_c_w18_two lin3w54_wlevel lin3e83_law.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e573_order lin3e659_bound lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e716_iter lin3e669_align lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e669_align lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e27_merge lin3e42_fast lin3e722_cap lin3e722_price lin3e723_intro lin3e724_tok lin3f10_guard lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_fin lin3e42_fast lin3e653_start lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e570_slots lin3e570_block lin3e725_tag lin3e722_price lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3f10_guard lin3e659_bound lin3e716_iter lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e725_tag lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
From L3 Require Import lin3f27_link lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3f27_link lin3e725_tag lin3e570_block lin3e767_fund lin3e722_price.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e566_stream lin3e288_reserve lin3e570_slots lin3e42_fast lin3e27_merge lin3e724_tok lin3e565_pass lin3e34_tr lin3f27_link lin3e767_fund.
Local Open Scope nat_scope.

(* lin3xi2_spent (gen_spent.py): THE ROW GUARDS after row two's extra visit at a date 0 mod 4.  Row two (date S x) with ONE BARE GAP in its slot; row three with its limit raised by one.
   low_formZ is lin3xd7_spent.low_formE2 (its text never used 2 mod 4 beyond x even). *)
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation horizonY := lin3e653_start.horizonY.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Definition zeroTwo k : Prop :=
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 x mod 4=0 /\ x<finalK k /\ 2*(8*k+64)<=x /\ (rowPrice d r x<lin3e227_upper.tollL (dP d))%Z /\ (rowPrice d r x<=AP (dP d))%Z /\
 (lin3e227_upper.tollL (dP d)<=rowPrice d r (S x))%Z /\ wideMarker d r (S x)+2<=S x/2 /\ 0<wideMarker d r (finalK k) /\ (2*rowPrice d r x<=11*4^Z.of_nat (dP d))%Z.
Lemma mod40 y : y mod 4=0 -> y mod 2=0.
Proof. intro E. pose proof (Nat.div_mod y 4 ltac:(lia)). pose proof (Nat.div_mod y 2 ltac:(lia)). pose proof (Nat.mod_upper_bound y 2 ltac:(lia)). lia. Qed.
Lemma date40 y : y mod 4=0 -> 12<=y -> y=thirdDate (thirdLength y)+3.
Proof. intros E L. unfold thirdDate,thirdLength. pose proof (Nat.div_mod y 4 ltac:(lia)). pose proof (Nat.div_mod (y-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (y-9) 4 ltac:(lia)). lia. Qed.
Definition bareTwo k : lin3e257_budget.fields :=
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 lin3f34_rows.extraFields (dP d) (rowPrice d r x) (feeAt d r (thirdDate (thirdLength x))).
Definition secondZ k : lin3f27_fold.rowD := (secondD k,initialUpper k,S (horizonX k),S (finalK k),bareTwo k).
Definition thirdZ k : lin3f27_fold.rowD :=
 let d:=lin3e572_depth.desc (lin3e572_real.thirdData k 0) in let r:=lin3e572_depth.base (lin3e572_real.thirdData k 0) in
 (d,r,horizonY k,S (thirdLength (horizonX k)),lin3e729_caller.returnFields d r (horizonY k)).
Section Zero.
Variable k:nat.
Hypothesis K : 7<=k.
Hypothesis E : zeroTwo k.
Local Notation d := (secondD k).
Local Notation r := (initialUpper k).
Local Notation x := (horizonX k).
Local Notation m := (S (finalK k)).
Lemma halfX : S x/2=x/2.
Proof. exact (lin3xd7_spent.half_evenS x (mod40 x (proj1 E))). Qed.
Theorem low_formZ : lin3h97_row.rowOK d r (S x) /\ lin3h97_scan.guardsW d r (S x) (S x/2) (m-S x) /\
 lin3e725_tag.pricesFit d r m (lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)) /\
 lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)=wideMarker d r (m-1).
Proof.
 destruct E as (M4 & J & Big & Tl & Cap & Toll & H0 & Last0 & _). cbv zeta in *.
 assert (Last:0<wideMarker d r (m-1)) by (replace (m-1) with (finalK k) by lia;exact Last0).
 pose proof (lin3e725_tag.plain_second k K) as Pl.
 destruct (proj2 (lin3e786_ready.second_ready k x (m-1) K (lin3e653_start.computed_second k K) ltac:(lia)) ltac:(lia)) as (V & Li & Rp & Du & Line & Mk).
 pose proof halfX as Half.
 assert (Du1:lin3e665_align.durable d r (S x)) by (intros v i Hv Hi;apply Du;[lia|rewrite <-Half;exact Hi]).
 assert (Mk1:lin3e695_turn.markedFrom d r (S x)) by (intros v i Hv Hi;apply Mk;[lia|rewrite <-Half;exact Hi]).
 pose proof (proj1 (lin3h95_scale.second_lean d r k (S x) K eq_refl eq_refl eq_refl Pl Rp ltac:(lia))) as Cl.
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 pose proof (proj2 (lin3e695_edge.first_iff d r (S x) V Rp) Toll) as Fi.
 pose proof (lin3e695_edge.forced_fit d r (S x) Rp Fi) as Fo.
 assert (Hf:S x/2<=S x) by (apply Nat.Div0.div_le_upper_bound;lia).
 assert (Mf:forall a,a<m-S x -> 0<wideMarker d r (S x+a) /\ wideMarker d r (S x+a)+2<=lin3e716_iter.savedCount d r (S x) (S x/2) a).
 { refine (lin3f58_keep.markers_from_last d r (S x) (m-S x) 1 V Li ltac:(cbn;lia) Fo H0 _).
   intros _. replace (S x+(m-S x)-1) with (m-1) by lia. exact Last. }
 assert (Gd:lin3h97_scan.guardsW d r (S x) (S x/2) (m-S x)).
 { intros a A. cbv zeta. destruct (Mf a A) as (M0 & M2). split;[exact M0|].
   split;[exact (lin3e716_iter.keep_later d r (S x) (S x/2) 1 V Li Rp Du1 Hf Fi Fo Mk1 a)|]. split;[|left;exact M2].
   destruct a as [|a];cbn [lin3e716_iter.savedCount].
   - rewrite Nat.add_0_r. rewrite Half. apply lin3e725_tag.tags_before;[exact Pl|pose proof (Nat.Div0.mul_div_le x 2);lia|].
     intros j Hj.
     refine (Z.le_trans _ _ _ _ Cap). change (rowPrice d r x) with (lin3e573_order.valueAt d r x (x/2)).
     assert (Hx2:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
     exact (lin3e573_order.mark_order d r x j x (x/2) (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(lia) Hx2 (le_n _) ltac:(lia)).
   - replace (S x+S a) with (S (S x+a)) by lia. exact (lin3e725_tag.emitted_tags d r (S x+a) Pl). }
 assert (Sv:lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)=wideMarker d r (m-1)).
 { destruct (m-S x) as [|t] eqn:Et;[lia|]. cbn [lin3e716_iter.savedCount]. f_equal. lia. }
 assert (L:128<=dP d) by (pose proof (proj1 (regPL k 2 ltac:(lia))) as F;change (976<=dP d) in F;lia).
 split;[exact (conj L (conj Line (conj Hp (conj Hm He))))|]. split;[exact Gd|]. split;[|exact Sv]. rewrite Sv.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. exact Tg.
Qed.
Theorem bare_ok : lin3i42_link.botOKG (dP d) (FE,3) (bareTwo k).
Proof.
 destruct E as (M4 & J & Big & Tl & Cap & Toll & H0 & Last & C5). cbv zeta in *.
 pose proof (lin3e725_tag.plain_second k K) as Pl.
 assert (R:RegA (dP d)) by exact (regA_PL k 2 ltac:(lia)).
 pose proof (proj1 (proj2 Pl)) as D4.
 pose proof (date40 x M4 ltac:(lia)) as Y. set (t:=thirdDate (thirdLength x)) in *.
 assert (Ym:(rowPrice d r x mod 4=3)%Z) by exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)).
 assert (Pay:forall i,1<=i<x -> lin3e722_price.earlyPrice (dP d) (rowPrice d r i)) by (intros i I;exact (lin3f26_base.second_early k i K (proj1 I) (proj2 I))).
 unfold bareTwo,lin3f34_rows.extraFields. cbv zeta. fold t. cbn [lin3i42_link.botOKG]. split;[|exact Logic.I].
 unfold lin3e768_pass.backGap. change 2%N with (Z.to_N 2). rewrite <-Z2N.inj_sub by lia. apply lin3x93_wide.rich_taggedW.
 refine (lin3x93_wide.wide_bandW (dP d) _ _ _ R D4 (Pay (S t) ltac:(lia)) (Pay (S (S t)) ltac:(lia)) (conj (lin3v18_slot.price_nonneg k K) (conj C5 Ym))).
Qed.
Theorem zero_free2 mg fr :
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> lin3w12_guards.freeAt mg (secondZ k) (fr,3) (FE,3).
Proof.
 intros R0 R1. destruct low_formZ as (Rk & Gd & Pf & Sv). pose proof bare_ok as Bg.
 pose proof E as (M4 & J & Big & _ & _ & _ & _ & Last & _). cbv zeta in *.
 assert (Pos:0<lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)) by (rewrite Sv;replace (m-1) with (finalK k) by lia;exact Last).
 assert (J1:S x<m) by lia.
 unfold lin3w12_guards.freeAt,secondZ. cbv zeta.
 exact (lin3w03_size.cut_gen mg _ _ _ m _ fr _ J1 Bg eq_refl
   (fun lo hi Lo Hi=>proj1 (lin3i49_form.guard_form mg _ _ _ m _ fr lo hi R0 R1 J1 Rk Gd Pf Pos Bg Lo Hi))).
Qed.
End Zero.
(* ROW THREE with its limit raised to S (thirdLength x) *)
Theorem three_free k mg fr j s :
 let d:=lin3e41_fin.d4K k 0 0 0 in let r:=lin3e566_law.thirdValue k 0 in let u:=horizonY k in let m:=thirdLength (horizonX k) in
 7<=k -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> s<=3 -> u=thirdDate j+s -> u<m -> 2*(8*k+64)<=u ->
 (lin3e227_upper.tollL (PL k 3)<=rowPrice d r u)%Z -> wideMarker d r u+2<=u/2 -> 0<wideMarker d r m -> lin3w12_rowg.freeRow mg d r u (S m) fr s.
Proof.
 intros d r u m K R0 R1 S0 U J Big Toll A Last.
 pose proof (lin3e653_start.computed_second k K) as X. pose proof (lin3e653_start.computed_third k K) as Y.
 assert (F:lin3h97_row.rowOK d r u /\ lin3h97_scan.guardsW d r u (u/2) (S m-u) /\
   lin3e725_tag.pricesFit d r (S m) (lin3e716_iter.savedCount d r u (u/2) (S m-u)) /\ lin3e716_iter.savedCount d r u (u/2) (S m-u)=wideMarker d r (S m-1)).
 { refine (lin3i12_keep.row_form d r 2 u (S m) (lin3e735_plain.plain_third k K) (lin3f57_third.third_rapid k ltac:(lia))
   (lin3f62_scale.third_clear k u K Big) _ ltac:(lia) ltac:(lia) (fun _=>lin3e729_ready.ready_third k _ _ K X Y J) ltac:(cbn;lia) Toll
   (lin3f58_third.third_funded k (u-1) K ltac:(fold u;lia)) A ltac:(replace (S m-1) with m by lia;exact Last)).
   pose proof (proj1 (regPL k 3 ltac:(lia))) as F. change (976<=dP d) in F. lia. }
 destruct F as (Ok & Gd & Pf & Sv).
 refine (lin3w12_rowg.cut_core mg d r u (S m) fr j s R0 R1 (regA_PL k 3 ltac:(clear - K;lia)) (proj1 (proj2 (lin3e735_plain.plain_third k K)))
   lin3e566_law.third_growth S0 U ltac:(lia) _ Ok Gd Pf Sv ltac:(replace (S m-1) with m by lia;exact Last)).
 intros i I. exact (lin3i49_rows.third_early k i K (proj1 I) (proj2 I)).
Qed.

(* lin3xu0_walk (stage lin3xu0, ROWGEN): HOW THE REGISTER WALKS ONE ROW, for EVERY row j of level k (j = 0 row two, 1 row three, 2+z the row profile k z) and every deadline m.
   cut_row   the price at the date pays the toll, marker 0 left at the last date before m, two markers to spare        -> front of the slot
   tall_row  the same without the two markers                                                                          (link form)
   tie_row   the date is the deadline
   odd_row   unpaid at an odd date (lin3xe2_row.low_free)
   spent_row unpaid at a date 2 mod 4, slot paidFields                                                                  -> F1
   bare_row  unpaid at a date 0 mod 4, slot one bare gap                                                                -> FE
   gone_row  paid, marker 0 gone at the last date before the deadline (the row AFTER a bare one, deadline raised by one) (link form)
   No statement here names a row. *)
From L3 Require lin3ya2_lean lin3v11_tie lin3e729_caller lin3e729_row lin3xu0_row lin3xt0_tall lin3xe2_row lin3w12_rowg lin3w03_size lin3xi2_link lin3xi2_gone lin3xi2_spent lin3xd7_spent lin3exv_edge lin3xf5_mark lin3x92_cap lin3x92_scan lin3e716_turn lin3i12_fee lin3i17_zone lin3w01_ties lin3w01_tiesb lin3x93_wide lin3xb7_link lin3e669_align lin3w11_rows lin3i12_keep lin3e768_pass.
From L3 Require lin3e20_zone lin3e27_merge lin3e288_reserve lin3e34_tr lin3e38_lvl lin3e40_w4 lin3e41_fin lin3e41_tow lin3e42_fast lin3e565_pass lin3e565_seed lin3e565_tail lin3e566_core lin3e566_law lin3e566_stream lin3e570_block lin3e570_row lin3e570_slots lin3e572_depth lin3e572_real lin3e573_order lin3e653_start lin3e659_bound lin3e665_align lin3e669_align lin3e695_edge lin3e695_turn lin3e716_iter lin3e722_cap lin3e722_place lin3e722_price lin3e723_intro lin3e724_tok lin3e725_tag lin3e729_ready lin3e735_plain lin3e767_fund lin3e767_walk lin3e93_sweep lin3e9_unit lin3f10_guard lin3f27_link lin3f34_rows lin3f56_lean lin3f58_keep lin3f58_third lin3f62_scale lin3h97_row lin3h97_scan lin3i42_link lin3i49_final lin3i49_form lin3m2_ahalf lin3r13_psi lin3v11_tierows lin3w12_guards lin3w54_third lin3x04_gap lin3x04_spent.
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
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation freeAt := lin3w12_guards.freeAt.
Local Notation linkAt := lin3xt0_tall.linkAt.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation toll d := (lin3e227_upper.tollL (dP d)).
(* the numbers of a row unpaid at an even date x (nothing names a row) *)
Definition evenRow d r x m : Prop :=
 x mod 2=0 /\ S x<m /\ 12<=x /\ (rowPrice d r x<=AP (dP d))%Z /\ (rowPrice d r x<toll d)%Z /\
 (toll d<=rowPrice d r (S x))%Z /\ wideMarker d r (S x)+2<=S x/2 /\ 0<wideMarker d r (m-1).
Section Row.
Variables (k j m:nat).
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Hypothesis Lr : x<rM k j.
Lemma lam2 : (2<=dlam d)%Z. Proof. rewrite (lin3xu0_row.row_lam k j K J). apply lin3e40_w4.lamT_ge. Qed.
Lemma early : forall i,1<=i<x -> lin3e722_price.earlyPrice (dP d) (rowPrice d r i).
Proof. intros i I. exact (lin3i12_fee.basic_early _ _ _ _ _ i (lin3xu0_row.row_basic k j K J) I). Qed.
Section Even.
Hypothesis E : evenRow d r x m.
Hypothesis Cl : lin3f56_lean.clearOK d r (S x).
Lemma half_same : S x/2=x/2.
Proof. exact (lin3xd7_spent.half_evenS x (proj1 E)). Qed.
Theorem even_form : lin3h97_row.rowOK d r (S x) /\ lin3h97_scan.guardsW d r (S x) (S x/2) (m-S x) /\
 lin3e725_tag.pricesFit d r m (lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)) /\
 lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)=wideMarker d r (m-1).
Proof.
 destruct E as (Ev & Jm & X12 & Cap & Tl & Toll & H0 & Last).
 pose proof (lin3xu0_row.row_plain k j K J) as Pl.
 destruct (lin3xu0_row.row_ready k j K J Lr) as (V & Li & Rp & Du & Line & Mk).
 pose proof half_same as Half. pose proof (lin3xu0_row.row_wide k j K J) as Wd.
 assert (Du1:lin3e665_align.durable d r (S x)) by (intros v i Hv Hi;apply Du;[lia|rewrite <-Half;exact Hi]).
 assert (Mk1:lin3e695_turn.markedFrom d r (S x)) by (intros v i Hv Hi;apply Mk;[lia|rewrite <-Half;exact Hi]).
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 pose proof (proj2 (lin3e695_edge.first_iff d r (S x) V Rp) Toll) as Fi.
 pose proof (lin3e695_edge.forced_fit d r (S x) Rp Fi) as Fo.
 assert (Hf:S x/2<=S x) by (apply Nat.Div0.div_le_upper_bound;lia).
 assert (Mf:forall a,a<m-S x -> 0<wideMarker d r (S x+a) /\ wideMarker d r (S x+a)+2<=lin3e716_iter.savedCount d r (S x) (S x/2) a).
 { refine (lin3f58_keep.markers_from_last d r (S x) (m-S x) (S j) V Li (lin3i49_form.retreat_two (S j)) Fo H0 _).
   intros _. replace (S x+(m-S x)-1) with (m-1) by lia. exact Last. }
 assert (Gd:lin3h97_scan.guardsW d r (S x) (S x/2) (m-S x)).
 { intros a A. cbv zeta. destruct (Mf a A) as (M0 & M2). split;[exact M0|].
   split;[exact (lin3e716_iter.keep_later d r (S x) (S x/2) (S j) V Li Rp Du1 Hf Fi Fo Mk1 a)|]. split;[|left;exact M2].
   destruct a as [|a];cbn [lin3e716_iter.savedCount].
   - rewrite Nat.add_0_r. rewrite Half. apply lin3e725_tag.tags_before;[exact Pl|pose proof (Nat.Div0.mul_div_le x 2);lia|].
     intros a0 Hj.
     refine (Z.le_trans _ _ _ _ Cap). change (rowPrice d r x) with (lin3e573_order.valueAt d r x (x/2)).
     assert (Hx2:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
     exact (lin3e573_order.mark_order d r x a0 x (x/2) (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(lia) Hx2 (le_n _) ltac:(lia)).
   - replace (S x+S a) with (S (S x+a)) by lia. exact (lin3e725_tag.emitted_tags d r (S x+a) Pl). }
 assert (Sv:lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)=wideMarker d r (m-1)).
 { destruct (m-S x) as [|t] eqn:Et;[lia|]. cbn [lin3e716_iter.savedCount]. f_equal. lia. }
 assert (L:128<=dP d) by lia.
 split;[exact (conj L (conj Line (conj Hp (conj Hm He))))|]. split;[exact Gd|]. split;[|exact Sv]. rewrite Sv.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. exact Tg.
Qed.
Theorem spent_slot : x mod 4=2 -> lin3i42_link.botOKG (dP d) (FE,3) (lin3f34_rows.paidFields (dP d) (rowPrice d r x) (slotFee d r x)).
Proof.
 intro M4. destruct E as (Ev & Jm & X12 & Cap & Tl & Toll & H0 & Last).
 pose proof (lin3xu0_row.row_plain k j K J) as Pl.
 set (P:=dP d).
 assert (R:RegA P) by exact (lin3xu0_row.row_reg k j K J).
 pose proof (proj1 (proj2 Pl)) as D. fold P in D.
 pose proof (proj1 (proj1 R)) as L976. assert (L128:128<=P) by lia.
 assert (D4:P mod 4=0) by exact D.
 set (h:=thirdLength x).
 assert (Y:x=S (thirdDate h)).
 { unfold h,thirdLength,thirdDate. pose proof (Nat.div_mod x 4 ltac:(lia)). pose proof (Nat.div_mod (x-9) 4 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(lia)). lia. }
 assert (Y0:(0<=rowPrice d r x)%Z).
 { pose proof (proj1 Pl) as V'. pose proof (Nat.Div0.mul_div_le x 2).
   exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V'))))) (lin3e669_align.floor_value d r x (x/2) V' ltac:(lia))). }
 change (rowPrice d r x<lin3e227_upper.tollL P)%Z in Tl.
 pose proof (lin3x04_spent.toll_eleven P R) as Te.
 assert (Yb:(0<=rowPrice d r x<=11*4^Z.of_nat P)%Z) by lia.
 assert (Ym:(rowPrice d r x mod 4=3)%Z).
 { exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)). }
 pose proof early as Pay. change (dP d) with P in Pay.
 assert (H4:thirdDate h=localDate h+4) by (unfold thirdDate,localDate;lia).
 pose proof (returned_band P _ _ _ R D (Pay (S (localDate h)) ltac:(lia)) (Pay (S (S (localDate h))) ltac:(lia)) (Pay (localDate h+3) ltac:(lia))) as B.
 assert (W:priceB P (savedAt d r (thirdDate h) (rowGap d r h)) /\ residueB P (savedAt d r (thirdDate h) (rowGap d r h))=3).
 { rewrite <-(kept_gap d r h lam2).
   unfold savedAt,keptAt,feeAt,returnGap. fold P.
   change 2%N with (Z.to_N 2). rewrite <-Z2N.inj_sub by lia.
   rewrite <-Y. exact (lin3x04_spent.saved_price2 P _ _ _ R D (Pay (thirdDate h) ltac:(lia)) Yb B). }
 destruct W as (Pb & Rb).
 destruct (lin3x04_gap.gap_large2 P (rowPrice d r x) 0 R D4 L128 (conj Yb Ym) ltac:(lia)) as ((G0 & G1) & Gr).
 assert (Eg:Z.to_N (Z.of_N (slotFee d r x)-4-MRof P (rowPrice d r x))=savedAt d r (thirdDate h) (rowGap d r h)).
 { unfold slotFee. cbv zeta. fold h P. unfold savedAt,save. fold P. cbv zeta. rewrite <-Y. unfold MRof. apply f_equal.
   repeat match goal with |- context[Z.of_N ?a] => generalize (Z.of_N a) end.
   repeat match goal with |- context[Z.of_nat (cOv ?a)] => generalize (Z.of_nat (cOv a)) end.
   repeat match goal with |- context[psi ?a ?b] => generalize (psi a b) end.
   generalize (PEc (S P) (KR P) true),(128*4^Z.of_nat P*rowPrice d r x)%Z. clear. intros. lia. }
 unfold lin3f34_rows.paidFields,lin3e767_walk.spentSlot. fold P. rewrite Eg.
 cbn [lin3i42_link.botOKG].
 split;[reflexivity|]. split;[exact D4|]. split.
 - unfold lin3e722_place.priceA. split;[|exact Gr]. split.
   + rewrite p4_eq. pose proof (og_full P R) as O. cbv zeta in O.
     assert (A1:(1<=4^Z.of_nat P)%Z) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia));lia).
     revert A1 O Y0. generalize (OGc (S P) (KR P) true) (rowPrice d r x) (4^Z.of_nat P)%Z. clear. intros O1 b A A1 O Y0.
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
Theorem even_free v f mg fr : lin3i42_link.botOKG (dP d) (FE,3) v -> lin3i42_link.botG (FE,3) v=f ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> freeAt mg (d,r,S x,m,v) (fr,3) f.
Proof.
 intros Bg Fb R0 R1. destruct even_form as (Rk & Gd & Pf & Sv). destruct E as (_ & Jm & _ & _ & _ & _ & _ & Last).
 assert (Pos:0<lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)) by (rewrite Sv;exact Last).
 exact (lin3w03_size.cut_gen mg _ _ _ m _ fr _ Jm Bg Fb
   (fun lo hi Lo Hi=>proj1 (lin3i49_form.guard_form mg _ _ _ m _ fr lo hi R0 R1 Jm Rk Gd Pf Pos Bg Lo Hi))).
Qed.
Theorem spent_row mg fr : x mod 4=2 -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) ->
 freeAt mg (d,r,S x,m,lin3f34_rows.paidFields (dP d) (rowPrice d r x) (slotFee d r x)) (fr,3) (F1,3).
Proof. intros M4 R0 R1. exact (even_free _ _ mg fr (spent_slot M4) eq_refl R0 R1). Qed.
Definition bareSlot : lin3e257_budget.fields := lin3f34_rows.extraFields (dP d) (rowPrice d r x) (feeAt d r (thirdDate (thirdLength x))).
Theorem bare_slot : x mod 4=0 -> (2*rowPrice d r x<=11*4^Z.of_nat (dP d))%Z -> lin3i42_link.botOKG (dP d) (FE,3) bareSlot.
Proof.
 intros M4 C5. destruct E as (Ev & Jm & X12 & Cap & Tl & Toll & H0 & Last).
 pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_reg k j K J) as R. pose proof (proj1 (proj2 Pl)) as D4.
 pose proof (lin3xi2_spent.date40 x M4 ltac:(lia)) as Y. set (t:=thirdDate (thirdLength x)) in *.
 assert (Ym:(rowPrice d r x mod 4=3)%Z) by exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)).
 assert (Y0:(0<=rowPrice d r x)%Z).
 { pose proof (proj1 Pl) as V'. pose proof (Nat.Div0.mul_div_le x 2).
   exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V'))))) (lin3e669_align.floor_value d r x (x/2) V' ltac:(lia))). }
 pose proof early as Pay.
 unfold bareSlot,lin3f34_rows.extraFields. cbv zeta. fold t. cbn [lin3i42_link.botOKG]. split;[|exact Logic.I].
 unfold lin3e768_pass.backGap. change 2%N with (Z.to_N 2). rewrite <-Z2N.inj_sub by lia. apply lin3x93_wide.rich_taggedW.
 exact (lin3x93_wide.wide_bandW (dP d) _ _ _ R D4 (Pay (S t) ltac:(lia)) (Pay (S (S t)) ltac:(lia)) (conj Y0 (conj C5 Ym))).
Qed.
Theorem bare_row mg fr : x mod 4=0 -> (2*rowPrice d r x<=11*4^Z.of_nat (dP d))%Z -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) ->
 freeAt mg (d,r,S x,m,bareSlot) (fr,3) (FE,3).
Proof. intros M4 C5 R0 R1. exact (even_free _ _ mg fr (bare_slot M4 C5) eq_refl R0 R1). Qed.
End Even.
(* PAID ROWS, any deadline m above the date *)
Section Paid.
Hypothesis Um : x<m.
Hypothesis Tl : (toll d<=rowPrice d r x)%Z.
Hypothesis Cl : lin3f56_lean.clearOK d r x.
Variables (h s:nat).
Hypothesis S3 : s<=3.
Hypothesis Es : x=thirdDate h+s.
Lemma nine : 9<=x. Proof. rewrite Es. unfold thirdDate. lia. Qed.
Theorem cut_row mg fr : wideMarker d r x+2<=x/2 -> 0<wideMarker d r (m-1) -> rOK mg -> rOK (mg+1) ->
 freeAt mg (d,r,x,m,lin3e729_caller.returnFields d r x) (fr,3) (frontOf s,3).
Proof.
 intros A Last R0 R1. pose proof (lin3xu0_row.row_wide k j K J) as Wd. pose proof nine as N9.
 pose proof (lin3xu0_row.row_plain k j K J) as Pl.
 assert (Rd:lin3e729_row.readyRow d r (S j) x m) by (intros _;exact (lin3xu0_row.row_ready k j K J Lr)).
 destruct (lin3i12_keep.row_form d r (S j) x m Pl (lin3xu0_row.row_rapid k j K J) Cl ltac:(lia) ltac:(lia) Um Rd (lin3i49_form.retreat_two (S j)) Tl
   (lin3xu0_row.row_fund k j K J (x-1) ltac:(lia)) A Last) as (Ok & Gd & Pf & Sv).
 exact (lin3w12_rowg.cut_core mg d r x m fr h s R0 R1 (lin3xu0_row.row_reg k j K J) (proj1 (proj2 Pl)) lam2 S3 Es Um early Ok Gd Pf Sv Last).
Qed.
Theorem tall_row mg fr : (valueAt d r (m-1) 0<=AP (dP d))%Z -> rOK mg -> rOK (mg+1) ->
 linkAt mg (d,r,x,m,lin3e729_caller.returnFields d r x) (fr,3) (frontOf s,3).
Proof.
 intros Zr R0 R1. assert (N9:9<=x) by (rewrite Es;unfold thirdDate;lia).
 exact (lin3xt0_tall.tall_link_lean k (S j) mg d r x m fr h s K ltac:(lia) (lin3xu0_row.row_lam k j K J) (lin3xu0_row.row_size k j K J)
   (conj eq_refl (proj2 (lin3xu0_row.row_basic k j K J))) (lin3xu0_row.row_rapid k j K J) (lin3xu0_row.row_marked k j K J Lr) (lin3ya2_lean.row_lean k j x K J ltac:(lia) (le_n _)) Um Tl Zr S3 Es R0 R1).
Qed.
End Paid.
(* MARKER 0 GONE at the last date h1 before the deadline S h1 *)
Theorem gone_row h1 h s mg fr : x<h1 -> (toll d<=rowPrice d r x)%Z -> lin3f56_lean.clearOK d r x -> s<=3 -> x=thirdDate h+s ->
 wideMarker d r x+2<=x/2 -> 0<wideMarker d r (h1-1) -> lin3exv_edge.spentMark d r h1 -> fr<>FV -> rOK mg -> rOK (mg+1) ->
 linkAt mg (d,r,x,S h1,lin3e729_caller.returnFields d r x) (fr,3) (frontOf s,3).
Proof.
 intros U Tl Cl S3 Es A Last (Ov & C64 & A0 & A1) Nf R0 R1.
 assert (N9:9<=x) by (rewrite Es;unfold thirdDate;lia). pose proof (lin3xu0_row.row_wide k j K J) as Wd. pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_rapid k j K J) as Rp.
 destruct (lin3xi2_gone.ap_room k j d r K (lin3xu0_row.row_is k j K J)) as (Ar & Au).
 destruct (lin3xu0_row.row_ready k j K J Lr) as (Vi & Li & _ & _ & _ & Mk).
 assert (Z0:wideMarker d r h1=0) by exact (lin3x92_cap.marker_gone d r h1 Ov).
 assert (Two:1<wideMarker d r (h1-1)) by (apply lin3xf5_mark.marker_two;[apply (Nat.div_le_lower_bound (h1-1) 2 2);lia|lia|lia]).
 assert (Rd:lin3e729_row.readyRow d r (S j) x h1) by (intros _;exact (lin3xu0_row.row_ready k j K J Lr)).
 destruct (lin3i12_keep.row_form d r (S j) x h1 Pl Rp Cl ltac:(lia) ltac:(lia) U Rd (lin3i49_form.retreat_two (S j)) Tl
   (lin3xu0_row.row_fund k j K J (x-1) ltac:(lia)) A Last) as (Ok & Gd & Pf & Sv).
 pose proof (proj2 (lin3e695_edge.first_iff d r x Vi Rp) Tl) as Fi. pose proof (lin3e695_edge.forced_fit d r x Rp Fi) as Fo.
 pose proof (lin3e716_turn.digits_from d r (S j) x Vi Li Mk Fo h1 ltac:(lia)) as Dg.
 destruct (lin3w12_rowg.slot_any d r h s x (lin3xu0_row.row_reg k j K J) (proj1 (proj2 Pl)) lam2 S3 Es early) as (Bk & Bf).
 intros fl lo hi ws Lo Hi Rest. refine (lin3xi2_link.link_gone mg d r x h1 _ (fr,3) fl lo hi ws _ _).
 - unfold lin3xi2_link.rowGuardN. cbv zeta.
   split;[exact R0|]. split;[exact R1|]. split;[lia|]. split;[exact U|]. split;[exact Ok|]. split;[exact Gd|]. split;[exact Pf|].
   split;[rewrite Sv;exact Two|]. split;[exact Z0|]. split;[exact Ov|]. split;[exact Dg|]. split.
   { intros T y Hy. refine (lin3x92_scan.zero_fee d r x h1 y Pl Cl ltac:(lia) ltac:(lia) Hy Z0 T _).
     assert (T0:(0<=toll d)%Z) by (pose proof (proj1 (proj2 (proj2 (proj2 Rp))));pose proof Rp as (_ & _ & _ & W0 & W1 & _);assert (0<4^Z.of_nat (dP d))%Z by (apply Z.pow_pos_nonneg;lia);lia).
     rewrite lin3e93_sweep.p4_eq. lia. }
   split;[reflexivity|]. split;[exact Nf|]. split;[exact (lin3v11_tie.botOK_2 _ _ _ Bk)|]. split;[exact Lo|lia].
 - rewrite (lin3v11_tie.botG_2 _ _ _ Bk),Bf. exact Rest.
Qed.
End Row.

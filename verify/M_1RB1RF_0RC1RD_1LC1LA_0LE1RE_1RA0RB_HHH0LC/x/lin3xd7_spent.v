From L3 Require lin3e20_zone lin3e27_merge lin3e288_reserve lin3e34_tr lin3e38_lvl lin3e40_w4 lin3e41_fin lin3e41_tow lin3e42_fast lin3e565_pass lin3e565_seed lin3e565_tail lin3e566_core lin3e566_law lin3e566_stream lin3e570_block lin3e570_row lin3e570_slots lin3e572_depth lin3e572_real lin3e573_order lin3e653_start lin3e659_bound lin3e665_align lin3e669_align lin3e695_edge lin3e695_turn lin3e716_iter lin3e722_cap lin3e722_place lin3e722_price lin3e723_intro lin3e724_tok lin3e725_tag lin3e729_ready lin3e735_plain lin3e767_fund lin3e767_walk lin3e93_sweep lin3e9_unit lin3f10_guard lin3f27_link lin3f34_rows lin3f56_lean lin3f58_keep lin3f58_third lin3f62_scale lin3h97_row lin3h97_scan lin3i42_link lin3i49_final lin3i49_form lin3m2_ahalf lin3r13_psi lin3v11_tierows lin3w12_guards lin3w54_third lin3x04_gap lin3x04_spent lin3e437_six lin3e554_source lin3e550_first lin3e668_law lin3e671_law lin3e786_ready lin3e786_switch lin3e786_test lin3e772_index lin3e774_residue lin3f26_base lin3h95_scale lin3v18_second lin3v18_slot lin3w03_size lin3w11_rows lin3w48_c_w11_tests lin3w48_c_w17_two lin3w48_c_w18_two lin3w54_wlevel lin3e83_law.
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

(* lin3xd7_spent: ROW TWO UNPAID AT A DATE 2 mod 4, main register, level a variable.
   low_formE2 / spent_okG2 / spent_free2 are the row-two twins of lin3w54_spent (row three);
   even_facts2 gets every premise from ONE boolean, lin3w54_wlevel.evenRowT at row index 0. *)
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Definition spentTwo k : Prop :=
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 x mod 4=2 /\ x<finalK k /\ 2*(8*k+64)<=x /\ (rowPrice d r x<lin3e227_upper.tollL (dP d))%Z /\ (rowPrice d r x<=AP (dP d))%Z /\
 (lin3e227_upper.tollL (dP d)<=rowPrice d r (S x))%Z /\ wideMarker d r (S x)+2<=S x/2 /\ 0<wideMarker d r (finalK k).
Lemma half_evenS y : y mod 2=0 -> S y/2=y/2.
Proof. intro E. pose proof (Nat.div_mod y 2 ltac:(lia)). pose proof (Nat.div_mod (S y) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S y) 2 ltac:(lia)). lia. Qed.
Lemma mod42 y : y mod 4=2 -> y mod 2=0.
Proof. intro E. pose proof (Nat.div_mod y 4 ltac:(lia)). pose proof (Nat.div_mod y 2 ltac:(lia)). pose proof (Nat.mod_upper_bound y 2 ltac:(lia)). lia. Qed.
Section Spent.
Variable k:nat.
Hypothesis K : 7<=k.
Hypothesis E : spentTwo k.
Local Notation d := (secondD k).
Local Notation r := (initialUpper k).
Local Notation x := (horizonX k).
Local Notation m := (S (finalK k)).
Lemma halfX : S x/2=x/2.
Proof. exact (half_evenS x (mod42 x (proj1 E))). Qed.
Theorem low_formE2 : lin3h97_row.rowOK d r (S x) /\ lin3h97_scan.guardsW d r (S x) (S x/2) (m-S x) /\
 lin3e725_tag.pricesFit d r m (lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)) /\
 lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)=wideMarker d r (m-1).
Proof.
 destruct E as (M4 & J & Big & Tl & Cap & Toll & H0 & Last0). cbv zeta in *.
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
Theorem spent_okG2 : lin3i42_link.botOKG (dP d) (FE,3) (lin3v18_second.spentFields k).
Proof.
 destruct E as (M4 & J & Big & Tl & Cap & Toll & H0 & Last). cbv zeta in *.
 pose proof (lin3e725_tag.plain_second k K) as Pl.
 set (P:=dP d) in *.
 assert (R:RegA P) by exact (regA_PL k 2 ltac:(lia)).
 pose proof (proj1 (proj2 Pl)) as D. fold P in D.
 pose proof (proj1 (proj1 R)) as L976. assert (L128:128<=P) by lia.
 assert (D4:P mod 4=0) by exact D.
 set (j:=thirdLength x).
 assert (Y:x=S (thirdDate j)).
 { unfold j,thirdLength,thirdDate. pose proof (Nat.div_mod x 4 ltac:(lia)). pose proof (Nat.div_mod (x-9) 4 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(lia)). lia. }
 pose proof (lin3v18_slot.price_nonneg k K) as Y0.
 pose proof (lin3x04_spent.toll_eleven P R) as Te.
 assert (Yb:(0<=rowPrice d r x<=11*4^Z.of_nat P)%Z) by lia.
 assert (Ym:(rowPrice d r x mod 4=3)%Z).
 { exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)). }
 assert (Pay:forall i,1<=i<x -> lin3e722_price.earlyPrice P (rowPrice d r i)).
 { intros i I. exact (lin3f26_base.second_early k i K (proj1 I) (proj2 I)). }
 assert (H4:thirdDate j=localDate j+4) by (unfold thirdDate,localDate;lia).
 pose proof (returned_band P _ _ _ R D (Pay (S (localDate j)) ltac:(lia)) (Pay (S (S (localDate j))) ltac:(lia)) (Pay (localDate j+3) ltac:(lia))) as B.
 assert (W:priceB P (savedAt d r (thirdDate j) (rowGap d r j)) /\ residueB P (savedAt d r (thirdDate j) (rowGap d r j))=3).
 { rewrite <-(kept_gap d r j (lin3e40_w4.lamT_ge 1)).
   unfold savedAt,keptAt,feeAt,returnGap. fold P.
   change 2%N with (Z.to_N 2). rewrite <-Z2N.inj_sub by lia.
   rewrite <-Y. exact (lin3x04_spent.saved_price2 P _ _ _ R D (Pay (thirdDate j) ltac:(lia)) Yb B). }
 destruct W as (Pb & Rb).
 destruct (lin3x04_gap.gap_large2 P (rowPrice d r x) 0 R D4 L128 (conj Yb Ym) ltac:(lia)) as ((G0 & G1) & Gr).
 assert (Eg:Z.to_N (Z.of_N (slotFee d r x)-4-MRof P (rowPrice d r x))=savedAt d r (thirdDate j) (rowGap d r j)).
 { unfold slotFee. cbv zeta. fold j P. unfold savedAt,save. fold P. cbv zeta. rewrite <-Y. unfold MRof. apply f_equal.
   repeat match goal with |- context[Z.of_N ?a] => generalize (Z.of_N a) end.
   repeat match goal with |- context[Z.of_nat (cOv ?a)] => generalize (Z.of_nat (cOv a)) end.
   repeat match goal with |- context[psi ?a ?b] => generalize (psi a b) end.
   generalize (PEc (S P) (KR P) true),(128*4^Z.of_nat P*rowPrice d r x)%Z. clear. intros. lia. }
 unfold lin3v18_second.spentFields. cbv zeta. fold P. rewrite Eg.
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
Lemma low_slotE : lin3v18_second.lowSlot k=lin3v18_second.spentFields k.
Proof. unfold lin3v18_second.lowSlot. rewrite (mod42 _ (proj1 E)). reflexivity. Qed.
Theorem spent_free2 mg fr :
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) ->
 lin3w12_guards.freeAt mg (lin3v18_second.secondLow k) (fr,3) (F1,3).
Proof.
 intros R0 R1. destruct low_formE2 as (Rk & Gd & Pf & Sv). pose proof spent_okG2 as Bg. pose proof low_slotE as Es.
 pose proof E as (M4 & J & Big & _ & _ & _ & _ & Last). cbv zeta in *.
 assert (Pos:0<lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)) by (rewrite Sv;replace (m-1) with (finalK k) by lia;exact Last).
 assert (J1:S x<m) by lia.
 unfold lin3w12_guards.freeAt,lin3v18_second.secondLow. cbv zeta. rewrite Es.
 exact (lin3w03_size.cut_gen mg _ _ _ m _ fr _ J1 Bg eq_refl
   (fun lo hi Lo Hi=>proj1 (lin3i49_form.guard_form mg _ _ _ m _ fr lo hi R0 R1 J1 Rk Gd Pf Pos Bg Lo Hi))).
Qed.
End Spent.
Theorem even_facts2 k X F U2 : 7<=k -> lin3e83_law.pK k=X -> Z.of_nat (finalK k)=F -> lin3w54_wlevel.evenRowT k 0 U2 (F+1) X=true ->
 Z.of_nat (horizonX k)=U2 /\ spentTwo k /\ lin3e786_switch.secondToll k=false /\ lin3e786_test.secondOK k=true.
Proof.
 intros K EX EF T. pose proof (lin3w54_wlevel.even_low _ _ _ _ _ T) as L9.
 pose proof (lin3w11_rows.row_second k K) as R.
 assert (Eu:exists h,Z.of_nat (S h)=U2) by (exists (Z.to_nat (U2-1));lia). destruct Eu as (h & Eu).
 destruct (lin3w54_wlevel.even_row k 0 _ _ U2 (F+1)%Z X (S h) (S (finalK k)) K R EX Eu ltac:(lia) T) as ((h' & Eh & S0) & M4 & J & B & _ & _ & Cap & Tl & Pd & Ma & Mb).
 injection Eh as <-.
 assert (E2:Z.of_nat (S h/2)=(U2/2)%Z) by (rewrite Nat2Z.inj_div,Eu;reflexivity).
 pose proof (lin3w11_rows.half_le (S h)) as Hf.
 pose proof T as T'. unfold lin3w54_wlevel.evenRowT in T'. repeat rewrite Bool.andb_true_iff in T'. destruct T' as ((((((((_ & T2) & T3) & _) & _) & _) & _) & _) & _).
 destruct (lin3w48_c_w18_two.second_low3 k h K S0
   (lin3w48_c_w18_two.over3_test k 0 (S h) (S h/2) _ _ X K EX Eu E2 Hf T2) (lin3w48_c_w17_two.under_test k 0 (S h) (S h/2) _ _ X K EX Eu E2 Hf T3))
   as (Hx & Toll & _ & _ & Ok). specialize (Ok (or_intror M4)).
 split;[rewrite Hx;exact Eu|]. split;[|exact (conj Toll Ok)].
 unfold spentTwo. cbv zeta. rewrite Hx. replace (S (finalK k)-1) with (finalK k) in Mb by lia.
 split;[exact M4|]. split;[lia|]. split;[lia|]. split;[exact Tl|]. split;[exact Cap|]. split;[exact Pd|exact (conj Ma Mb)].
Qed.

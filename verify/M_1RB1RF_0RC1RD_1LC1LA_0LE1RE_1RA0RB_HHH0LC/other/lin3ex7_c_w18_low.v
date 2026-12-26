From L3 Require lin3e227_upper lin3e316_wide lin3e38_lvl lin3e41_fin lin3e41_tow lin3e437_six lin3e554_source lin3e570_row lin3e573_order lin3e579_age lin3e652_bound lin3e653_start lin3e659_bound lin3e665_align lin3e668_law lin3e671_law lin3e695_edge lin3e695_turn lin3e716_iter lin3e725_tag lin3e786_ready lin3e786_switch lin3e786_test lin3e83_law lin3e9_inv lin3e9_unit lin3ex7_c_w11_tests lin3ex7_c_w12_level lin3ex7_c_w17_two lin3ex7_c_w18_two lin3ex7_pow lin3f10_guard lin3f27_link lin3f56_lean lin3f58_keep lin3h95_scale lin3h97_row lin3h97_scan lin3i42_link lin3i49_form lin3v18_second lin3v18_slot lin3w03_size lin3w11_rows lin3w12_guards.
From L3 Require Import lin3e786_test.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e38_lvl lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker.
From L3 Require Import lin3e716_iter.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt wideMarker.
From L3 Require Import lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt wideMarker.
From L3 Require Import lin3e668_law lin3e786_switch lin3f10_guard.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_fin lin3e437_six lin3e554_source lin3e653_start lin3e570_row lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e671_law lin3e786_switch lin3e83_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3f10_guard lin3e659_bound lin3e716_iter.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e725_tag lin3e786_switch lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
From L3 Require Import lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3f27_link.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e695_turn.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3f27_link lin3e659_bound lin3f56_lean lin3e716_iter lin3e665_align lin3e695_turn lin3e725_tag lin3e41_fin lin3e695_edge lin3f58_keep lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice tollL rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3e725_tag lin3f27_link.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Notation finalK k := (finalCall (lin3e671_law.rootDate k)).
Local Notation slotOf := lin3ex7_c_w12_level.slotOf.
Local Notation gfront := lin3i42_link.gfront.
Lemma step_mod a b c m : (0<m -> a mod m=c -> b mod m=c -> (4*a-3*b) mod m=c)%Z.
Proof.
 intros M A B. pose proof (Z.div_mod a m ltac:(lia)) as Ea. pose proof (Z.div_mod b m ltac:(lia)) as Eb.
 rewrite A in Ea. rewrite B in Eb. pose proof (Z.mod_pos_bound a m M) as Bd. rewrite A in Bd.
 symmetry. apply (Z.mod_unique_pos _ m (4*(a/m)-3*(b/m)) c Bd). nia.
Qed.
Lemma half_odd x : x mod 2=1 -> S x/2=S (x/2).
Proof.
 intro M. pose proof (Nat.div_mod x 2 ltac:(lia)). pose proof (Nat.div_mod (S x) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S x) 2 ltac:(lia)). lia.
Qed.
Lemma aligned_next d r x : lin3e41_tow.LvD d -> 1<=x -> x mod 2=1 -> lin3e695_turn.markedFrom d r x -> lin3e579_age.alignedScan d r (S x).
Proof.
 intros D X M Mk j J. rewrite (half_odd x M) in J.
 assert (H:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
 destruct (Nat.le_gt_cases j (x/2)) as [A|A];[exact (Mk (S x) j ltac:(lia) A)|].
 replace j with (S (x/2)) by lia. rewrite (lin3e652_bound.adjacent d r (S x) (x/2) D ltac:(lia)).
 replace (S x-1) with x by lia.
 apply step_mod;[apply lin3e9_inv.mZ_pos|exact (Mk (S x) _ ltac:(lia) (le_n _))|exact (Mk x _ (le_n _) (le_n _))].
Qed.
Theorem low_form k m : 7<=k -> let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 x mod 2=1 -> 2*(8*k+64)<=x -> S x<m -> (rowPrice d r x<=AP (dP d))%Z ->
 (tollL (dP d)<=rowPrice d r (S x))%Z -> wideMarker d r (S x)+2<=S x/2 -> 0<wideMarker d r (m-1) ->
 lin3h97_row.rowOK d r (S x) /\ lin3h97_scan.guardsW d r (S x) (S x/2) (m-S x) /\
 lin3e725_tag.pricesFit d r m (lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)) /\
 lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)=wideMarker d r (m-1).
Proof.
 intros K d r x Od Big J Cap Toll H0 Last.
 pose proof (lin3e725_tag.plain_second k K) as Pl. fold d r in Pl.
 destruct (proj2 (lin3e786_ready.second_ready k x (m-1) K (lin3e653_start.computed_second k K) ltac:(lia)) ltac:(lia)) as (V & Li & Rp & Du & Line & Mk).
 fold d r in V,Li,Rp,Du,Line,Mk.
 pose proof (aligned_next d r x (proj1 V) ltac:(lia) Od Mk) as Al.
 pose proof (lin3e695_turn.marked_later d r (S x) (proj1 V) (lin3e41_fin.hres3_T k ltac:(lia)) Al) as Mk1.
 pose proof (lin3e665_align.later_aligned d r (S x) (proj1 V) (lin3e316_wide.wide_middle k _ _ _ ltac:(lia)) (lin3e41_fin.hres3_T k ltac:(lia)) Al) as Du1.
 pose proof (proj1 (lin3h95_scale.second_lean d r k (S x) K eq_refl eq_refl eq_refl Pl Rp ltac:(lia))) as Cl.
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 pose proof (proj2 (lin3e695_edge.first_iff d r (S x) V Rp) Toll) as Fi.
 pose proof (lin3e695_edge.forced_fit d r (S x) Rp Fi) as Fo.
 assert (Half:S x/2<=S x) by (apply Nat.Div0.div_le_upper_bound;lia).
 assert (Mf:forall a,a<m-S x -> 0<wideMarker d r (S x+a) /\ wideMarker d r (S x+a)+2<=lin3e716_iter.savedCount d r (S x) (S x/2) a).
 { refine (lin3f58_keep.markers_from_last d r (S x) (m-S x) 1 V Li ltac:(cbn;lia) Fo H0 _).
   intros _. replace (S x+(m-S x)-1) with (m-1) by lia. exact Last. }
 assert (Gd:lin3h97_scan.guardsW d r (S x) (S x/2) (m-S x)).
 { intros a A. cbv zeta. destruct (Mf a A) as (M0 & M2). split;[exact M0|].
   split;[exact (lin3e716_iter.keep_later d r (S x) (S x/2) 1 V Li Rp Du1 Half Fi Fo Mk1 a)|]. split;[|left;exact M2].
   destruct a as [|a];cbn [lin3e716_iter.savedCount].
   - rewrite Nat.add_0_r. apply lin3e725_tag.tags_before;[exact Pl|rewrite (half_odd x Od);pose proof (Nat.Div0.mul_div_le x 2);lia|].
     intros j Hj. rewrite (half_odd x Od) in Hj.
     refine (Z.le_trans _ _ _ _ Cap). change (rowPrice d r x) with (lin3e573_order.valueAt d r x (x/2)).
     assert (Hx2:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
     exact (lin3e573_order.mark_order d r x j x (x/2) (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(lia) Hx2 (le_n _) ltac:(lia)).
   - replace (S x+S a) with (S (S x+a)) by lia. exact (lin3e725_tag.emitted_tags d r (S x+a) Pl). }
 assert (Sv:lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)=wideMarker d r (m-1)).
 { destruct (m-S x) as [|t] eqn:E;[lia|]. cbn [lin3e716_iter.savedCount]. f_equal. lia. }
 assert (L:128<=dP d) by (pose proof (proj1 (regPL k 2 ltac:(lia))) as F;change (976<=dP d) in F;lia).
 split;[exact (conj L (conj Line (conj Hp (conj Hm He))))|]. split;[exact Gd|]. split;[|exact Sv]. rewrite Sv.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. exact Tg.
Qed.
Definition oddT k (X F U2:Z) : bool :=
 (lin3ex7_c_w11_tests.safeT k 0 (U2-1) X && lin3ex7_c_w18_two.over3T k 0 U2 (U2/2) X && lin3ex7_c_w17_two.underT k 0 U2 (U2/2) X
  && lin3ex7_c_w11_tests.highT k 0 (U2+1) ((U2+1)/2) X && lin3ex7_c_w11_tests.highT k 0 (U2+1) ((U2+1)/2-2) X && lin3ex7_c_w11_tests.zeroT k 0 F X
  && (U2 mod 2=?1) && (U2+1<=?F) && (2*(8*Z.of_nat k+64)<=?U2))%Z%bool.
Definition lowFront (s:nat) : lin3f27_link.front := match s with 0=>lin3f27_link.FV | _=>lin3f27_link.F1 end.
Local Opaque lin3ex7_c_w11_tests.safeT lin3ex7_c_w11_tests.highT lin3ex7_c_w11_tests.zeroT lin3ex7_c_w18_two.over3T lin3ex7_c_w17_two.underT.
Theorem odd_facts k X F U2 : 7<=k -> pK k=X -> Z.of_nat (finalK k)=F -> oddT k X F U2=true ->
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 Z.of_nat x=U2 /\ secondToll k=false /\ lin3e786_test.secondOK k=true /\ x mod 2=1 /\ lin3v18_second.lowOK k /\ x<finalK k /\ 2*(8*k+64)<=x /\
 (tollL (dP d)<=rowPrice d r (S x))%Z /\ wideMarker d r (S x)+2<=S x/2 /\ 0<wideMarker d r (finalK k).
Proof.
 intros K EX EF T d r x. unfold oddT in T. repeat rewrite Bool.andb_true_iff in T.
 destruct T as ((((((((T1 & T2) & T3) & T4) & T5) & T6) & T7) & T8) & T9).
 apply Z.eqb_eq in T7. apply Z.leb_le in T8. apply Z.leb_le in T9.
 assert (Eh:exists h,Z.of_nat (S h)=U2) by (exists (Z.to_nat (U2-1));lia). destruct Eh as (h & EU).
 pose proof (lin3w11_rows.half_le (S h)) as Hf.
 assert (E2:Z.of_nat (S h/2)=(U2/2)%Z) by (rewrite Nat2Z.inj_div,EU;reflexivity).
 assert (M2:S h mod 2=1) by (apply Nat2Z.inj;rewrite Nat2Z.inj_mod,EU;exact T7).
 destruct (lin3ex7_c_w18_two.second_low3 k h K (lin3ex7_c_w11_tests.safe_test k 0 h (U2-1)%Z X K EX ltac:(lia) T1)
   (lin3ex7_c_w18_two.over3_test k 0 (S h) (S h/2) _ _ X K EX EU E2 Hf T2) (lin3ex7_c_w17_two.under_test k 0 (S h) (S h/2) _ _ X K EX EU E2 Hf T3))
   as (Hx & Toll & Cap & Wx & Ok). specialize (Ok (or_introl M2)).
 assert (Q:4<=S h/2) by (apply Nat.div_le_lower_bound;lia).
 pose proof (half_odd _ M2) as Half. pose proof (lin3w11_rows.half_le (S (S h))) as Hf2.
 assert (E3:Z.of_nat (S (S h)/2)=((U2+1)/2)%Z) by (rewrite Nat2Z.inj_div;f_equal;lia).
 pose proof (lin3w11_rows.row_second k K) as R.
 assert (Back:wideMarker d r (S x)+2<=S x/2).
 { unfold x. rewrite Hx. apply (lin3w11_rows.row_back k 0 _ _ (S (S h)) (S (S h)/2-2) K R);[lia|].
   exact (lin3ex7_c_w11_tests.high_test k 0 (S (S h)) (S (S h)/2-2) (U2+1)%Z ((U2+1)/2-2)%Z X K EX ltac:(lia) ltac:(rewrite <-E3;lia) ltac:(lia) T5). }
 split;[unfold x;rewrite Hx;exact EU|]. split;[exact Toll|]. split;[exact Ok|]. split;[unfold x;rewrite Hx;exact M2|]. split.
 { intros _. fold x. split;[unfold x;rewrite Hx;exact Cap|]. intros _. left. fold d r x.
   assert (Hs:S x/2=S (x/2)) by (apply half_odd;unfold x;rewrite Hx;exact M2). rewrite <-Hs. exact Back. }
 split;[unfold x;rewrite Hx;clear -EU EF T8;lia|]. split;[unfold x;rewrite Hx;clear -EU T9;lia|]. split.
 { unfold x. rewrite Hx. apply (lin3w11_rows.row_paid k 0 _ _ (S (S h)) K R).
   exact (lin3ex7_c_w11_tests.high_test k 0 (S (S h)) (S (S h)/2) (U2+1)%Z ((U2+1)/2)%Z X K EX ltac:(lia) E3 Hf2 T4). }
 split;[exact Back|].
 apply (lin3w11_rows.row_wide k 0 _ _ (finalK k) K R);[clear -EU EF T8 T9;lia|].
 exact (lin3ex7_c_w11_tests.zero_test k 0 (finalK k) F X K EX EF T6).
Qed.
Theorem odd_free k X F U2 mg fr : 7<=k -> pK k=X -> Z.of_nat (finalK k)=F -> oddT k X F U2=true ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) ->
 lin3w12_guards.freeAt mg (lin3v18_second.secondLow k) (fr,3) (lowFront (slotOf U2),3).
Proof.
 intros K EX EF T R0 R1. destruct (odd_facts k X F U2 K EX EF T) as (E2 & Toll & _ & Od & Ok & J & Big & Pd & Ma & Mb).
 set (m:=S (finalK k)).
 assert (Mb':0<wideMarker (secondD k) (initialUpper k) (m-1)) by (replace (m-1) with (finalK k) by (unfold m;lia);exact Mb).
 destruct (low_form k m K Od Big ltac:(unfold m;lia) (proj1 (Ok Od)) Pd Ma Mb') as (Rk & Gd & Pf & Sv).
 assert (Pos:0<lin3e716_iter.savedCount (secondD k) (initialUpper k) (S (horizonX k)) (S (horizonX k)/2) (m-S (horizonX k))) by (rewrite Sv;exact Mb').
 assert (N9:9<=horizonX k) by lia.
 destruct (lin3ex7_c_w12_level.slot_at _ _ E2 N9) as (Sl & Es).
 assert (Y:(0<=rowPrice (secondD k) (initialUpper k) (horizonX k)<=AP (dP (secondD k)))%Z) by exact (conj (lin3v18_slot.price_nonneg k K) (proj1 (Ok Od))).
 assert (Fr:lin3i42_link.botG (lin3f27_link.FE,3) (lin3v18_second.lowSlot k)=(lowFront (slotOf U2),3)).
 { assert (Two:slotOf U2=0 \/ slotOf U2=2).
   { assert (H:forall a s,s<=3 -> (9+4*a+s) mod 2=1 -> s=0 \/ s=2).
     { clear. intros a s S M. replace (9+4*a+s) with (1+s+(4+2*a)*2) in M by lia. rewrite Nat.Div0.mod_add in M.
       destruct s as [|[|[|[|s]]]];cbn in M;lia. }
     rewrite Es in Od. exact (H _ _ Sl Od). }
   destruct Two as [E|E];rewrite E in Es |- *.
   - rewrite Nat.add_0_r in Es. exact (proj2 (lin3v18_slot.low_slot_none k _ K Es Y)).
   - exact (proj2 (lin3v18_slot.low_slot_word k _ K Es Y)). }
 unfold lin3w12_guards.freeAt,lin3v18_second.secondLow. cbv zeta. fold (finalK k). fold m.
 assert (Bg:lin3i42_link.botOKG (dP (secondD k)) (lin3f27_link.FE,3) (lin3v18_second.lowSlot k)) by exact (proj1 (lin3v18_slot.low_slot_odd k K Od Ok)).
 assert (J1:S (horizonX k)<m) by (unfold m;lia).
 exact (lin3w03_size.cut_gen mg _ _ _ m _ fr _ J1 Bg Fr
   (fun lo hi Lo Hi=>proj1 (lin3i49_form.guard_form mg _ _ _ m _ fr lo hi R0 R1 J1 Rk Gd Pf Pos Bg Lo Hi))).
Qed.
End WidthS.

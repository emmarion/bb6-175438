(* lin3xs6_z_w36_row: lin3w36_row WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w36_row. *)
From L3 Require lin3e105_skel lin3e20_zone lin3e227_upper lin3e257_budget lin3e288_reserve lin3e318_three lin3e39_inst lin3e40_w4 lin3e41_tow lin3e42_fast lin3e525_tick lin3e565_seed lin3e566_stream lin3e570_block lin3e570_row lin3e573_order lin3e657_gap lin3e659_bound lin3e665_align lin3e669_align lin3e695_drop lin3e695_edge lin3e695_turn lin3e707_cost lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e722_price lin3e725_tag lin3e729_caller lin3e729_slots lin3e766_place lin3e766_roll lin3e766_turn lin3e766_view lin3e93_sweep lin3e9_inv lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3f26_generic lin3f27_link lin3xs6_z_f27_link lin3f40_pay lin3xs6_z_f40_pay lin3f54_fee lin3f55_rows lin3xs6_z_f55_rows lin3f56_lean lin3f57_rear lin3xs6_z_f57_rear lin3f58_keep lin3i12_rows lin3i42_link lin3xs6_z_i42_link lin3i49_form lin3xs6_z_i49_form lin3v15_empty lin3xs6_z_v15_empty lin3v18_second lin3v18_slot lin3w07_rowp lin3xs6_z_w07_rowp lin3w18_low lin3xs6_z_w18_low.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e20_zone lin3e41_tow lin3e105_skel lin3e227_upper lin3e525_tick lin3e573_order lin3e657_gap lin3e659_bound lin3e707_cost lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e695_drop lin3e39_inst lin3e318_three lin3e669_align lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e669_align lin3e93_sweep.
From L3 Require Import lin3e42_fast lin3e722_price lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e42_fast lin3e565_seed lin3e570_row lin3e570_block lin3e714_train lin3xs6_z_e714_train lin3e725_tag lin3e722_price lin3e729_slots lin3e93_sweep.
From L3 Require Import lin3e257_budget lin3e105_skel lin3e766_roll lin3e729_slots lin3f26_generic lin3e93_sweep.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e227_upper lin3e525_tick lin3e93_sweep.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e707_cost lin3e659_bound lin3e716_iter lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
From L3 Require Import lin3e725_tag lin3e93_sweep.
From L3 Require Import lin3e105_skel lin3e257_budget lin3e729_slots lin3e729_caller lin3f26_generic lin3f27_link lin3xs6_z_f27_link lin3e93_sweep.
From L3 Require Import lin3e20_zone lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3e695_turn lin3f57_rear lin3xs6_z_f57_rear.
From L3 Require Import lin3f54_fee lin3f55_rows lin3xs6_z_f55_rows lin3e570_row lin3e695_drop lin3f27_link lin3xs6_z_f27_link lin3f26_generic lin3e659_bound lin3e729_caller lin3f56_lean lin3e716_iter lin3e318_three lin3e665_align lin3e695_turn lin3e725_tag lin3e40_w4 lin3e695_edge lin3f58_keep lin3f57_rear lin3xs6_z_f57_rear.
From L3 Require Import lin3e725_tag lin3f40_pay lin3xs6_z_f40_pay lin3f27_link lin3xs6_z_f27_link lin3f54_fee.
From L3 Require Import lin3w36_row.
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
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice tollL rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Open Scope nat_scope.
Local Notation hold := lin3e288_reserve.hold.
Local Notation earlyPrice := lin3e722_price.earlyPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation gapAt := lin3e657_gap.gapAt.
Local Transparent lin3e573_order.valueAt lin3e570_row.rowPrice.
Local Opaque lin3e573_order.valueAt lin3e570_row.rowPrice.
Section Row.
Variables (d:ldat) (r:Z) (x m i:nat).
Hypothesis R : RegA (dP d).
Hypothesis A : lin3e725_tag.plainRow d r.
Hypothesis M : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Lm : dlam d=lamT i.
Hypothesis Rp : lin3e318_three.rapid d.
Hypothesis Ln : linedUp d.
Hypothesis Mk : lin3e695_turn.markedFrom d r x.
Hypothesis Hr : ((dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0)%Z.
Hypothesis Du : lin3e665_align.durable d r (S x).
Hypothesis X9 : 9<=x.
Hypothesis Od : x mod 2=1.
Hypothesis J : S x<m.
Hypothesis Fund : forall a,a<x -> lin3e570_row.rowFund d r a.
Hypothesis Cap : (rowPrice d r x<=AP (dP d))%Z.
Hypothesis Cl : lin3f56_lean.clearOK d r (S x).
Hypothesis Toll : (tollL (dP d)<=rowPrice d r (S x))%Z.
Hypothesis H0 : wideMarker d r (S x)+2<=S x/2.
Hypothesis Last : 0<wideMarker d r (m-1).
Lemma price0 : (0<=rowPrice d r x)%Z.
Proof.
 pose proof (proj1 A) as V. pose proof (Nat.Div0.mul_div_le x 2).
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (lin3e669_align.floor_value d r x (x/2) V ltac:(lia))).
Qed.
Lemma early_all : forall a,1<=a<x -> earlyPrice (dP d) (rowPrice d r a).
Proof.
 intros a I. destruct (lin3e570_block.price_bounds _ _ _ (Fund a ltac:(lia))) as [L0 U0].
 split;[exact L0|]. split;[lia|].
 exact (lin3e725_tag.plain_digit d r a (a/2) A ltac:(pose proof (Nat.Div0.mul_div_le a 2);lia)).
Qed.
Theorem low_keep : lin3f57_rear.shortKeep d r (S x) (m-S x) /\ lin3f26_generic.row_guards d r (S x) (S x/2) (m-S x) /\
 lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)=wideMarker d r (m-1).
Proof.
 pose proof (proj1 A) as V.
 pose proof (lin3w18_low.aligned_next d r x (proj1 V) ltac:(lia) Od Mk) as Al.
 pose proof (lin3e695_turn.marked_later d r (S x) (proj1 V) Hr Al) as Mk1.
 pose proof (proj2 (lin3e695_edge.first_iff d r (S x) V Rp) Toll) as Fi.
 pose proof (lin3e695_edge.forced_fit d r (S x) Rp Fi) as Fo.
 assert (Half:S x/2<=S x) by (apply Nat.Div0.div_le_upper_bound;lia).
 assert (Mf:forall a,a<m-S x -> 0<wideMarker d r (S x+a) /\ wideMarker d r (S x+a)+2<=lin3e716_iter.savedCount d r (S x) (S x/2) a).
 { refine (lin3f58_keep.markers_from_last d r (S x) (m-S x) i V Lm (lin3i49_form.retreat_two i) Fo H0 _).
   intros _. replace (S x+(m-S x)-1) with (m-1) by lia. exact Last. }
 split;[exact (conj (ex_intro _ i Lm) (conj Du (conj Fi (conj Fo (conj Mk1 Mf)))))|]. split.
 - intros a T. cbv zeta. destruct (Mf a T) as (P0 & P2). split;[exact P0|]. split;[exact P2|].
   split;[exact (lin3e716_iter.keep_later d r (S x) (S x/2) i V Lm Rp Du Half Fi Fo Mk1 a)|].
   destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + rewrite Nat.add_0_r. apply lin3e725_tag.tags_before;[exact A|rewrite (lin3w18_low.half_odd x Od);pose proof (Nat.Div0.mul_div_le x 2);lia|].
     intros j Hj. rewrite (lin3w18_low.half_odd x Od) in Hj.
     refine (Z.le_trans _ _ _ _ Cap). change (rowPrice d r x) with (lin3e573_order.valueAt d r x (x/2)).
     assert (Hx2:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
     exact (lin3e573_order.mark_order d r x j x (x/2) (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(lia) Hx2 (le_n _) ltac:(lia)).
   + replace (S x+S a) with (S (S x+a)) by lia. exact (lin3e725_tag.emitted_tags d r (S x+a) A).
 - destruct (m-S x) as [|t] eqn:E;[lia|]. cbn [lin3e716_iter.savedCount]. f_equal. lia.
Qed.
Theorem cross_fee j : x=thirdDate j ->
 exists n G,returnFields d r x=(n,G,None,None) /\ crossOf d r x=(S n,sixGap (dP d),Some (hold (dP d) G (rowPrice d r x)),None) /\
  lin3f54_fee.feeOK2 (dP d) (hold (dP d) G (rowPrice d r x)).
Proof.
 intro E. pose proof early_all as Pay. pose proof price0 as Y0.
 pose proof (proj1 (proj2 A)) as D4. assert (L2:(2<=dlam d)%Z) by (rewrite Lm;apply lin3e40_w4.lamT_ge).
 destruct (lin3i12_rows.none_bottom d r j R D4 L2 ltac:(rewrite <-E;exact Pay)) as [F T]. rewrite <-E in F.
 pose proof (proj1 (proj1 R)) as Sz.
 pose proof (big_price (dP d) ltac:(lia)) as Bp. pose proof (lin3f54_fee.next_scale (dP d)) as S4.
 do 2 eexists. split;[exact F|]. unfold crossOf. rewrite F. split;[reflexivity|].
 destruct T as [[G0 G1] Gr]. set (G:=lin3e566_stream.rowGap d r j) in *.
 assert (Lo:(64*p4 (dP d)+4<=Z.of_N G)%Z) by lia.
 destruct (lin3v15_empty.hold_cap (dP d) G _ (proj1 R) Lo (conj Y0 Cap)) as [_ [K0 K1]].
 pose proof (lin3v15_empty.hold_res (dP d) G _ (proj1 R) Lo (conj Y0 Cap)) as Kr.
 split;[|split;[lia|]].
 - intros q Q. pose proof (lin3e707_cost.small_cost (dP d) q ltac:(lia) ltac:(unfold limit in Q;lia)). lia.
 - unfold lin3e105_skel.rN in *. rewrite Kr. exact Gr.
Qed.
Theorem cross_pair j : x=thirdDate j+2 -> lin3w07_rowp.pairSlot (dP d) (crossOf d r x).
Proof.
 intro E. pose proof early_all as Pay. pose proof price0 as Y0.
 pose proof (proj1 (proj2 A)) as D4. assert (L2:(2<=dlam d)%Z) by (rewrite Lm;apply lin3e40_w4.lamT_ge).
 pose proof (lin3v18_slot.cross_word d r j R D4 L2 _ ltac:(rewrite <-E;exact Pay) (conj Y0 Cap)) as H.
 rewrite <-E in H. unfold crossOf. destruct (returnFields d r x) as [[[n G] a] [b|]].
 - destruct H as [(_ & _ & Pr) _]. do 3 eexists. split;[reflexivity|exact Pr].
 - destruct H as [_ H]. exfalso. cbn [lin3i42_link.botG fst snd] in H. discriminate H.
Qed.
Lemma odd_kind : exists j,x=thirdDate j \/ x=thirdDate j+2.
Proof. exact (lin3v18_slot.odd_phase x X9 Od). Qed.
Theorem cross_guard mg fr lo hi :
 rOK mg -> rOK (mg+2) -> 64<=lo -> Z.to_nat (mg-536870912)+(Pnx (dP d)+37)<=lo -> hi+rowGrow d r (S x) m+3<=limit (dP d) ->
 lin3xs6_z_w07_rowp.rowGuard3 mg d r (S x) m (crossOf d r x) fr lo hi.
Proof.
 intros R0 R2 L64 Lo Hi. destruct low_keep as (Kp & Gd & Sv).
 destruct (lin3f56_lean.lean_triple d r (S x) A Rp ltac:(lia) Cl) as (Hp & Hm & He).
 pose proof (proj1 (proj1 R)) as Sz.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) A) as Tg. replace (S (m-1)) with m in Tg by lia.
 assert (Nv:afterGaps fr (wideMarker d r (m-1))<>FV) by (destruct (wideMarker d r (m-1));[inversion Last|destruct fr;discriminate]).
 destruct odd_kind as (j & [E|E]).
 - left. unfold lin3xs6_z_f55_rows.rowGuard2. cbv zeta. rewrite Sv.
   split;[exact R0|]. split;[exact R2|]. split;[lia|]. split;[exact Ln|]. split;[intros _;exact (conj Hp (conj Hm He))|].
   split;[exact Gd|]. split;[exact Tg|]. split;[intros _;exact Nv|]. split.
   + destruct (cross_fee j E) as (n & G & _ & Ec & Fo). rewrite Ec.
     destruct (m-S x) as [|t] eqn:Et;[lia|]. cbn [midFront].
     split;[discriminate|]. split;[reflexivity|exact Fo].
   + split;[exact L64|]. split;[clear -Lo;lia|exact Hi].
 - right. unfold lin3xs6_z_w07_rowp.rowGuardP. cbv zeta. rewrite Sv.
   split;[exact R0|]. split;[exact R2|]. split;[lia|]. split;[exact Ln|]. split;[lia|].
   split;[exact Hp|]. split;[exact Hm|]. split;[exact He|]. split;[exact Gd|]. split;[exact Tg|]. split;[exact Nv|].
   split;[exact (cross_pair j E)|]. split;[exact L64|]. split;[clear -Lo;lia|exact Hi].
Qed.
Local Transparent lin3f27_link.rowFront lin3f27_link.rowGrow.
End Row.

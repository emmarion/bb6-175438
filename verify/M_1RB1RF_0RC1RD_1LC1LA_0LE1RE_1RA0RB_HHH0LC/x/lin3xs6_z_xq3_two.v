(* lin3xs6_z_xq3_two: lin3xq3_two WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xq3_two. *)
From L3 Require lin3xd7_spent lin3xs6_z_xd7_spent lin3e735_plain lin3f57_third lin3f58_third lin3f34_rows lin3x93_wide lin3x93_slotg lin3i12_rows lin3i12_keep lin3f62_scale lin3w12_rowg lin3xs6_z_w12_rowg lin3w48_c_w11_tests lin3w48_c_w12_level lin3xs6_z_w48_c_w12_level lin3w48_c_w17_two lin3w48_c_w18_two lin3w48_c_w17_rest lin3xs6_z_w48_c_w17_rest lin3e597_fund lin3e566_law lin3e572_real lin3e729_ready lin3i48_shape lin3i49_final lin3e768_choose lin3e20_zone lin3e27_merge lin3e288_reserve lin3e34_tr lin3e38_lvl lin3e40_w4 lin3e41_fin lin3e41_tow lin3e42_fast lin3e565_pass lin3e565_seed lin3e565_tail lin3e566_core lin3e566_law lin3e566_stream lin3e570_block lin3e570_row lin3e570_slots lin3e572_depth lin3e572_real lin3e573_order lin3e653_start lin3e659_bound lin3e665_align lin3e669_align lin3e695_edge lin3e695_turn lin3e716_iter lin3e722_cap lin3e722_place lin3e722_price lin3e723_intro lin3e724_tok lin3e725_tag lin3e729_ready lin3e735_plain lin3e767_fund lin3e767_walk lin3e93_sweep lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3f34_rows lin3f56_lean lin3f58_keep lin3f58_third lin3f62_scale lin3h97_row lin3h97_scan lin3i42_link lin3xs6_z_i42_link lin3i49_final lin3i49_form lin3xs6_z_i49_form lin3m2_ahalf lin3r13_psi lin3v11_tierows lin3xs6_z_v11_tierows lin3w12_guards lin3xs6_z_w12_guards lin3w54_third lin3x04_gap lin3x04_spent lin3e437_six lin3e554_source lin3e550_first lin3e668_law lin3e671_law lin3e786_ready lin3e786_switch lin3e786_test lin3e772_index lin3e774_residue lin3f26_base lin3h95_scale lin3v18_second lin3v18_slot lin3w03_size lin3xs6_z_w03_size lin3w11_rows lin3w48_c_w11_tests lin3w48_c_w17_two lin3w48_c_w18_two lin3w54_wlevel lin3xs6_z_w54_wlevel lin3e83_law.
From L3 Require lin3xi2_spent lin3xs6_z_xi2_spent lin3f26_generic lin3f17_row lin3xs6_z_f17_row lin3f80_f26_generic lin3xs6_z_f80_f26_generic lin3f79_base lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3e729_slots lin3e729_caller lin3f16_older lin3xs6_z_f16_older lin3e108_l1s lin3b2_rle lin3e39_sz lin3e331_unit lin3e766_roll lin3w11_size lin3xs6_z_w11_size lin3i49_form lin3xs6_z_i49_form lin3e714_train lin3xs6_z_e714_train lin3e41_tow lin3e221_loop lin3e714_reserve lin3xs6_z_e714_reserve lin3e768_pass.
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
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3f10_guard lin3xs6_z_f10_guard lin3e714_train lin3xs6_z_e714_train lin3b2_rle lin3e221_loop lin3e714_reserve lin3xs6_z_e714_reserve lin3e108_l1s lin3f16_older lin3xs6_z_f16_older.
From L3 Require Import lin3xq3_two.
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
Local Open Scope nat_scope.
Local Open Scope nat_scope.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation zeroTwo := lin3xi2_spent.zeroTwo.
Local Notation bareTwo := lin3xi2_spent.bareTwo.
Local Notation secondZ := lin3xi2_spent.secondZ.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Section Zero.
Variable k:nat.
Hypothesis K : 7<=k.
Hypothesis E : zeroTwo k.
Local Notation d := (secondD k).
Local Notation r := (initialUpper k).
Local Notation x := (horizonX k).
Local Notation m := (S (finalK k)).
Theorem two_guards : lin3h97_row.rowOK d r (S x) /\ lin3f26_generic.row_guards d r (S x) (S x/2) (m-S x) /\
 lin3e725_tag.pricesFit d r m (lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)) /\
 lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)=wideMarker d r (m-1).
Proof.
 destruct E as (M4 & J & Big & Tl & Cap & Toll & H0 & Last0 & _). cbv zeta in *.
 assert (Last:0<wideMarker d r (m-1)) by (replace (m-1) with (finalK k) by lia;exact Last0).
 pose proof (lin3e725_tag.plain_second k K) as Pl.
 destruct (proj2 (lin3e786_ready.second_ready k x (m-1) K (lin3e653_start.computed_second k K) ltac:(lia)) ltac:(lia)) as (V & Li & Rp & Du & Line & Mk).
 pose proof (lin3xs6_z_xi2_spent.halfX k E) as Half.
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
 assert (Gd:lin3f26_generic.row_guards d r (S x) (S x/2) (m-S x)).
 { intros a A. cbv zeta. destruct (Mf a A) as (M0 & M2). split;[exact M0|]. split;[exact M2|].
   split;[exact (lin3e716_iter.keep_later d r (S x) (S x/2) 1 V Li Rp Du1 Hf Fi Fo Mk1 a)|].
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
Theorem bare_link y s : let P2:=dP d in
 4<=finalK k-x -> 64<=y -> P2+35<=y -> Pnx P2+35<=y+4*(P2+3) -> y+(finalK k-x)*(P2+3)+finalK k+x+4<=limit P2 ->
 margin 21 (p4 P2) lin3e93_sweep.K1 1 y 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  frontAt 22 (Pnx P2) FE (y+(finalK k-x)*(P2+3)+x/2+2) e /\
  forall T,den (rowsRuns [secondZ k] T) 0inf=obj (den T 0inf).
Proof.
 intros P2 T4 Y64 Yp Lo Hi H. destruct two_guards as ((L & Ln & Hp & Hm & He) & Gd & [Len Tg] & Sv).
 pose proof (lin3xs6_z_xi2_spent.halfX k E) as Half. fold P2 in L,Tg.
 assert (Et:m-S x=S (finalK k-x-1)) by lia.
 set (c:=lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)) in *.
 assert (Cm:c<=finalK k).
 { rewrite Sv. replace (m-1) with (finalK k) by lia. pose proof (lin3w11_size.wide_half d r (finalK k)). pose proof (Nat.Div0.div_le_upper_bound (finalK k) 2 (finalK k) ltac:(lia)). lia. }
 assert (X2:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
 destruct (gaps_front 21 P2 F1 _ y s ltac:(lia) L Tg Y64 ltac:(rewrite Len;lia) H) as (e1 & E1 & M1).
 rewrite Len in M1. cbn [afterGaps gapAdj] in M1. rewrite Nat.sub_0_r in M1.
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 assert (TT:(m-S x)*(P2+3)=(finalK k-x)*(P2+3)) by (f_equal;lia).
 destruct (lin3xs6_z_f80_f26_generic.row_rewind_c d r (S x) L Ln Hp Hm He 21 (S x) (S x/2) (m-S x) ltac:(lia) (le_n _) Gd true (y+c) e1 ltac:(lia)
   ltac:(fold P2 c;rewrite TT,Half;clear - Hi X2;lia) M1) as (o2 & l2 & e2 & w & Run2 & M2 & Sz & D2).
 fold P2 c in Sz. rewrite TT,Half in Sz. rewrite Et in M2,Sz. cbn iota in M2,Sz.
 assert (W:w=y+(finalK k-x)*(P2+3)+x/2+1) by (clear - Sz;lia). clear Sz.
 assert (M4':4*(P2+3)<=(finalK k-x)*(P2+3)) by (apply Nat.mul_le_mono_r;exact T4).
 clear TT. set (pr:=(finalK k-x)*(P2+3)) in *. clearbody pr.
 pose proof (lin3xs6_z_f23_read.lift_any 21 (p4 P2) (Pnx P2) lin3e93_sweep.KE 0 w 3 e2 ltac:(unfold rOK;lia) ltac:(apply lin3f27_link.p4_nonneg) ltac:(clear - W M4' Lo;lia) M2) as M3.
 change (21+1)%Z with 22%Z in M3.
 pose proof (lin3xs6_z_xi2_spent.bare_ok k K E) as (Bg & _). fold P2 in Bg.
 pose proof (lin3i49_form.limit_mono P2 (Pnx P2) ltac:(unfold Pnx;clear;lia)) as LM.
 destruct (gaps_front 22 (Pnx P2) FE [_] w e2 ltac:(lia) ltac:(unfold Pnx;clear - L;lia) (Forall_cons _ Bg (Forall_nil _)) ltac:(clear - W Y64;lia)
   ltac:(cbn [length];clear - W Hi LM X2;lia) M3) as (e3 & E3 & M5).
 cbn [length afterGaps gapAdj] in M5. pose proof (lin3f79_base.vtrainC_okL _ _ _ E3) as Run3.
 do 2 eexists. exists e3.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[replace (y+pr+x/2+2) with (w+1-0) by (clear - W;lia);exact M5|].
 intro T. unfold secondZ. cbn [lin3f27_fold.rowsRuns]. unfold rowRuns,lin3e766_roll.afterPasses. rewrite trailRuns_den,lin3e331_unit.markers,D2.
 unfold bareTwo,lin3f34_rows.extraFields,lin3e729_slots.slotRuns. cbv zeta. rewrite trailRuns_den. reflexivity.
Qed.
End Zero.

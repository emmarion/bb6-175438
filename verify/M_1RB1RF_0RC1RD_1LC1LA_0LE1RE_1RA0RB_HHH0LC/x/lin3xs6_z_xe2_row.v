(* lin3xs6_z_xe2_row: lin3xe2_row WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xe2_row. *)
From L3 Require lin3e105_skel lin3e20_zone lin3e227_upper lin3e257_budget lin3e288_reserve lin3e318_three lin3e39_inst lin3e40_w4 lin3e41_tow lin3e42_fast lin3e525_tick lin3e565_seed lin3e566_stream lin3e570_block lin3e570_row lin3e573_order lin3e657_gap lin3e659_bound lin3e665_align lin3e669_align lin3e695_drop lin3e695_edge lin3e695_turn lin3e707_cost lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e722_price lin3e725_tag lin3e729_caller lin3e729_slots lin3e766_place lin3e766_roll lin3e766_turn lin3e766_view lin3e93_sweep lin3e9_inv lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3f26_generic lin3f27_link lin3xs6_z_f27_link lin3f40_pay lin3xs6_z_f40_pay lin3f54_fee lin3f55_rows lin3xs6_z_f55_rows lin3f56_lean lin3f57_rear lin3xs6_z_f57_rear lin3f58_keep lin3i12_rows lin3i42_link lin3xs6_z_i42_link lin3i49_form lin3xs6_z_i49_form lin3v15_empty lin3xs6_z_v15_empty lin3v18_second lin3v18_slot lin3w07_rowp lin3xs6_z_w07_rowp lin3w18_low lin3xs6_z_w18_low lin3w36_row lin3xs6_z_w36_row lin3w12_guards lin3xs6_z_w12_guards lin3w03_size lin3xs6_z_w03_size lin3e584_row lin3e584_plan lin3f59_rows lin3w11_rows lin3i43_lean lin3e729_ready lin3e763_facts lin3e648_initial lin3e648_wide lin3f58_third lin3f57_third lin3e735_plain lin3e695_line lin3e566_law lin3e41_fin lin3i49_rows lin3v11_tierows lin3xs6_z_v11_tierows lin3e653_start lin3e565_tail.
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
From L3 Require Import lin3xe2_row.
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
Local Open Scope nat_scope.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation freeAt := lin3xs6_z_w12_guards.freeAt.
Local Notation crossOf := lin3w36_row.crossOf.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation earlyPrice := lin3e722_price.earlyPrice.
Section Low.
Variables (d:ldat) (r:Z) (x m i:nat).
Hypothesis G : ready d r x i.
Hypothesis O : oddRow d r x m.
Lemma ready_durable : lin3e665_align.durable d r (S x).
Proof.
 destruct G as (_ & A & _ & _ & _ & Ln & Mk & Hr & X9 & _). destruct O as (Od & _).
 exact (lin3e665_align.later_aligned d r (S x) (proj1 (proj1 A)) (proj1 Ln) Hr (lin3w18_low.aligned_next d r x (proj1 (proj1 A)) ltac:(lia) Od Mk)).
Qed.
Local Ltac feed := first [eassumption|exact ready_durable].
Local Ltac open := pose proof ready_durable as Du;pose proof G as G';destruct G' as (R & A & M & Lm & Rp & Ln & Mk & Hr & X9 & Fu & Cl);pose proof O as O';destruct O' as (Od & J & Cap & Ch & Toll & H0 & Last).
Lemma low_early : forall a,1<=a<x -> earlyPrice (dP d) (rowPrice d r a).
Proof. open. eapply lin3xs6_z_w36_row.early_all;feed. Qed.
Lemma low_slot : lin3i42_link.botOKG (dP d) (lin3f27_link.FE,3) (crossOf d r x) /\ lin3i42_link.botG (lin3f27_link.FE,3) (crossOf d r x)=(lowFront x,3).
Proof.
 pose proof low_early as Pay. open.
 assert (Y0:(0<=rowPrice d r x)%Z) by (eapply lin3xs6_z_w36_row.price0;feed).
 assert (L2:(2<=dlam d)%Z) by (rewrite Lm;apply lin3e40_w4.lamT_ge).
 pose proof (proj1 (proj2 A)) as D4.
 destruct (lin3v18_slot.odd_phase x X9 Od) as (j & [E|E]).
 - pose proof (lin3v18_slot.cross_none d r j R D4 L2 (rowPrice d r x) ltac:(rewrite <-E;exact Pay) (conj Y0 Cap)) as H.
   unfold lowFront. replace (x mod 4) with 1. 2:{ rewrite E. unfold lin3e565_seed.thirdDate. replace (9+4*j) with (1+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
   rewrite <-E in H. unfold lin3w36_row.crossOf. destruct (returnFields d r x) as [[[n g] a] b]. exact H.
 - pose proof (lin3v18_slot.cross_word d r j R D4 L2 (rowPrice d r x) ltac:(rewrite <-E;exact Pay) (conj Y0 Cap)) as H.
   unfold lowFront. replace (x mod 4) with 3. 2:{ rewrite E. unfold lin3e565_seed.thirdDate. replace (9+4*j+2) with (3+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
   rewrite <-E in H. unfold lin3w36_row.crossOf. destruct (returnFields d r x) as [[[n g] a] b]. exact H.
Qed.
Theorem low_free mg fr : rOK mg -> rOK (mg+1) -> freeAt mg (lowOf d r x m) (fr,3) (lowFront x,3).
Proof.
 intros R0 R1. destruct low_slot as (Bg & Fb). open.
 assert (Kp:lin3f57_rear.shortKeep d r (S x) (m-S x) /\ lin3f26_generic.row_guards d r (S x) (S x/2) (m-S x) /\
  lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)=wideMarker d r (m-1)) by (eapply lin3xs6_z_w36_row.low_keep;feed).
 destruct Kp as (_ & Gd & Sv).
 destruct (lin3f56_lean.lean_triple d r (S x) A Rp ltac:(lia) Cl) as (Hp & Hm & He).
 pose proof (proj1 (proj1 R)) as Sz.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) A) as Tg. replace (S (m-1)) with m in Tg by lia.
 assert (Rk:lin3h97_row.rowOK d r (S x)) by (split;[lia|exact (conj Ln (conj Hp (conj Hm He)))]).
 unfold lin3xs6_z_w12_guards.freeAt,lowOf.
 refine (lin3xs6_z_w03_size.cut_gen mg d r (S x) m _ fr _ J Bg Fb
   (fun lo hi Lo Hi=>proj1 (lin3xs6_z_i49_form.guard_form mg d r (S x) m _ fr lo hi R0 R1 J Rk _ _ _ Bg Lo Hi))).
 - intros a T. destruct (Gd a T) as (P0 & P2 & KK & TT). split;[exact P0|]. split;[exact KK|]. split;[exact TT|left;exact P2].
 - rewrite Sv. exact Tg.
 - rewrite Sv. exact Last.
Qed.
End Low.

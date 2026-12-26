(* lin3xs6_z_x04_lowrow: lin3x04_lowrow WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x04_lowrow. *)
From L3 Require lin3e105_skel lin3e111_marg lin3e20_zone lin3e223_place lin3e227_upper lin3e27_merge lin3e288_reserve lin3e318_three lin3e34_tr lin3e40_w4 lin3e41_tow lin3e42_fast lin3e437_six lin3e550_first lin3e554_source lin3e565_pass lin3e565_seed lin3e565_tail lin3e566_core lin3e566_stream lin3e570_block lin3e570_row lin3e570_slots lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_line lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e722_price lin3e723_intro lin3e724_tok lin3e725_tag lin3e767_fund lin3e786_switch lin3e93_sweep lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3f23_bottom lin3f26_base lin3f26_generic lin3f27_link lin3xs6_z_f27_link lin3f31_ten lin3xs6_z_f31_ten lin3f54_fee lin3f55_rows lin3xs6_z_f55_rows lin3f56_lean lin3f57_rear lin3xs6_z_f57_rear lin3m2_ahalf lin3r13_psi lin3v18_second lin3v18_slot lin3x04_gap lin3x04_spent.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e41_tow lin3e105_skel lin3e111_marg lin3e223_place lin3e227_upper lin3e659_bound lin3e671_law lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e318_three lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e671_law lin3e93_sweep.
From L3 Require Import lin3e668_law lin3e27_merge lin3e42_fast lin3e722_price lin3e723_intro lin3e724_tok lin3e786_switch lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e437_six lin3e554_source lin3e42_fast lin3e653_start lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e570_slots lin3e570_block lin3e714_train lin3xs6_z_e714_train lin3e725_tag lin3e722_price lin3e93_sweep.
From L3 Require Import lin3f26_base lin3e105_skel lin3f23_bottom lin3f26_generic lin3e93_sweep.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e20_zone lin3e27_merge lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e671_law lin3e786_switch lin3e223_place lin3e93_sweep.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e659_bound lin3e716_iter lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
From L3 Require Import lin3e653_start lin3e437_six lin3e554_source lin3e725_tag lin3e786_switch lin3e668_law lin3f23_bottom lin3e93_sweep.
From L3 Require Import lin3f26_base lin3e111_marg lin3e105_skel lin3f26_generic lin3f27_link lin3xs6_z_f27_link lin3e93_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3f31_ten lin3xs6_z_f31_ten lin3f54_fee lin3f55_rows lin3xs6_z_f55_rows lin3e725_tag lin3f23_bottom lin3e570_block lin3e767_fund lin3e722_price.
From L3 Require Import lin3e566_stream lin3e288_reserve lin3e570_slots lin3e42_fast lin3e27_merge lin3e724_tok lin3e565_pass lin3e34_tr lin3e695_line lin3f27_link lin3xs6_z_f27_link lin3f31_ten lin3xs6_z_f31_ten lin3f54_fee lin3f55_rows lin3xs6_z_f55_rows lin3e767_fund.
From L3 Require Import lin3x04_lowrow.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Theorem low_row_guard2 k lo hi :
 let C:=lin3e671_law.rootDate k in let P2:=Pnx (upperP k) in
 let d:=lin3e437_six.secondD k in let r:=initialUpper k in let x:=lin3e653_start.horizonX k in let m:=lin3e668_law.finalCall C in
 7<=k -> x mod 4=2 -> lin3e786_switch.secondToll k=false -> x<m ->
 lin3e659_bound.wideMarker d r x=x/2 -> lin3f56_lean.clearOK d r (S x) -> lin3f57_rear.shortKeep d r (S x) (m-x) ->
 64<=lo -> Pnx P2+37<=lo+midLow d r (S x) (S m) -> hi+rowGrow d r (S x) (S m)+3<=lin3e714_train.limit P2 ->
 rowGuard2 21 d r (S x) (S m) (lin3v18_second.spentFields k) F1 lo hi /\
 rowFront d r (S x) (S m) (lin3v18_second.spentFields k) F1=F1.
Proof.
 intros C P2 d r x m K X4 Toll Xm Wx Cl Kp Lo Mid Hi.
 pose proof (plain_second k K) as Pl. fold d r in Pl.
 assert (R:RegA (dP d)) by exact (regA_PL k 2 ltac:(lia)).
 pose proof (proj1 (proj1 R)) as L976.
 assert (Rp:lin3e318_three.rapid d) by exact (lin3e318_three.middle_rapid k _ _ _ ltac:(lia)).
 assert (Half:S x/2=x/2).
 { pose proof (Nat.div_mod x 4 ltac:(lia)). pose proof (Nat.div_mod x 2 ltac:(lia)). pose proof (Nat.div_mod (S x) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound x 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S x) 2 ltac:(lia)). lia. }
 assert (Et:S m-S x=m-x) by lia.
 assert (X3:3<=S x) by (pose proof (Nat.Div0.mod_le x 4);clear -X4 H;lia).
 assert (Ta:exists a,m-x=S a) by (exists (m-x-1);lia). destruct Ta as (a & Ta).
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp X3 Cl) as (Hp & Hm & He).
 assert (F0:pricesFit d r (S x) (S x/2)).
 { rewrite Half,<-Wx. exact (emitted_tags d r x Pl). }
 pose proof (guards_first d r (S x) (m-x) Pl Rp F0 Kp) as Gd.
 pose proof (spent_guard k K X4 Toll) as Bg. cbv zeta in Bg. fold d in Bg.
 split.
 - unfold rowGuard2. cbv zeta. rewrite Et.
   split;[unfold lin3xs6_z_f10_guard.rOK;lia|]. split;[unfold lin3xs6_z_f10_guard.rOK;lia|]. split;[lia|].
   split;[exact (lin3e695_line.second_lined k K)|].
   split;[intros _;exact (conj Hp (conj Hm He))|]. split;[exact Gd|].
   split.
   { rewrite Ta. cbn [lin3e716_iter.savedCount]. replace (S x+a) with m by lia. exact (emitted_tags d r m Pl). }
   split;[intros _ E;destruct (lin3e716_iter.savedCount d r (S x) (S x/2) (m-x));discriminate|].
   split;[rewrite Ta;exact Bg|]. split;[exact Lo|]. split;[exact Mid|exact Hi].
 - unfold rowFront. rewrite Et,Ta. reflexivity.
Qed.

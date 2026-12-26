From L3 Require lin3e20_zone lin3e38_lvl lin3e40_w4 lin3e41_tow lin3e42_fast lin3e437_six lin3e554_source lin3e565_seed lin3e566_law lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e714_train lin3e716_iter lin3e725_tag lin3e726_cap lin3e729_caller lin3e786_ready lin3f10_guard lin3f26_base lin3f27_link lin3f56_lean lin3h95_scale lin3h97_row lin3i42_link lin3v13_link lin3v13_scan lin3w12_rowg lin3w14_rewind lin3w24_tight.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e38_lvl lin3e41_tow lin3e659_bound lin3e671_law lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e716_iter.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e668_law lin3e42_fast lin3f10_guard.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e437_six lin3e554_source lin3e42_fast lin3e653_start lin3e565_seed lin3e714_train lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3f26_base.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3f10_guard lin3e659_bound lin3e716_iter lin3e714_train.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e725_tag lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
From L3 Require Import lin3f26_base lin3e729_caller lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e20_zone lin3f27_link.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3f27_link lin3e659_bound lin3e729_caller lin3f56_lean lin3e716_iter lin3e725_tag lin3e566_law lin3e40_w4 lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3e725_tag lin3f27_link.
Local Open Scope nat_scope.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Theorem second_guardsV k : let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in let m:=finalK k in
 7<=k -> x<m -> lin3w24_tight.endsPaid k (lin3e671_law.rootDate k) ->
 lin3v13_scan.guardsV d r x (x/2) (S m-x) /\ 0<lin3e659_bound.wideMarker d r m.
Proof.
 intros d r x m K J E.
 pose proof (lin3w24_tight.second_layers k (lin3e671_law.rootDate k) K (lin3e671_law.root_date k K) E ltac:(fold m x;lia)) as Ly.
 cbv zeta in Ly. fold d r x m in Ly. unfold lin3w24_tight.layersOK in Ly. cbv zeta in Ly. destruct Ly as (P0 & H0 & Kp & Pf & Rg).
 destruct E as (_ & Pd & _). fold d r x in Pd.
 split.
 - intros a A. cbv zeta. destruct a as [|b].
   + cbn [lin3e716_iter.savedCount]. rewrite Nat.add_0_r. split;[exact P0|]. split;[exact Kp|]. split;[exact Pf|].
     right. split;[reflexivity|]. destruct (Nat.eq_dec (lin3e659_bound.wideMarker d r x) (x/2)) as [Q|Q].
     * right. split;[exact Q|]. rewrite Q. exact Pd.
     * left. lia.
   + destruct (Rg b ltac:(lia)) as (A1 & A2 & A3 & A4). rewrite <-(lin3w14_rewind.saved_shift d r x (x/2) b) in A2,A3,A4.
     replace (S x+b) with (x+S b) in A1,A2,A3,A4 by lia.
     split;[exact A1|]. split;[exact A3|]. split;[exact A4|]. left. left. exact A2.
 - destruct (Rg (m-S x) ltac:(lia)) as (A1 & _). replace (S x+(m-S x)) with m in A1 by lia. exact A1.
Qed.
Theorem second_tight k mg fr j s : let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in let m:=S (finalK k) in let v:=returnFields d r x in
 7<=k -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> 2*(8*k+64)<=x -> S x<m -> s<=3 -> x=thirdDate j+s ->
 lin3w24_tight.endsPaid k (lin3e671_law.rootDate k) ->
 (forall lo hi,Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r x m+4<=lin3e714_train.limit (dP d) ->
   lin3v13_link.rowGuardV mg d r x (x/2) m v (fr,3) lo hi) /\
 lin3i42_link.botG (lin3f27_link.FE,3) v=(lin3w12_rowg.frontOf s,3).
Proof.
 intros d r x m v K R0 R1 Big J S3 Es E.
 destruct (second_guardsV k K ltac:(fold x;unfold m in J;lia) E) as (Gv & Pos). fold d r x in Gv,Pos. fold m in Gv.
 pose proof (lin3e653_start.computed_second k K) as X. fold x in X.
 pose proof (lin3e725_tag.plain_second k K) as Pl. fold d r in Pl.
 destruct (lin3e726_cap.second_ready k K) as [V Rp]. fold d r in V,Rp.
 pose proof (proj1 (lin3h95_scale.second_lean d r k x K eq_refl (scale3_here k) (offset3_here k) Pl Rp Big)) as Cl.
 destruct (lin3f56_lean.lean_triple d r x Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 assert (L:128<=dP d). { pose proof (proj1 (regPL k 2 ltac:(lia))) as F. change (976<=dP d) in F. lia. }
 assert (Ok:lin3h97_row.rowOK d r x).
 { split;[exact L|]. split;[|exact (conj Hp (conj Hm He))].
   destruct (proj2 (lin3e786_ready.second_ready k x (finalK k) K X ltac:(unfold m in J;lia)) ltac:(unfold m in J;lia)) as (_ & _ & _ & _ & Lu & _). exact Lu. }
 destruct (lin3w12_rowg.slot_any d r j s x (regA_PL k 2 ltac:(lia)) (proj1 (proj2 Pl)) (lin3e40_w4.lamT_ge 1) S3 Es
   (fun i I=>lin3f26_base.second_early k i K (proj1 I) (proj2 I))) as (Bg & Fb).
 split;[|exact Fb]. intros lo hi Lo Hi.
 assert (Sv:lin3e716_iter.savedCount d r x (x/2) (m-x)=lin3e659_bound.wideMarker d r (finalK k)).
 { replace (m-x) with (S (finalK k-x)) by (unfold m;unfold m in J;lia). cbn [lin3e716_iter.savedCount]. f_equal. unfold m in J. lia. }
 assert (T0:exists t,m-x=S t) by (exists (m-x-1);lia). destruct T0 as (t & Et).
 unfold lin3v13_link.rowGuardV. cbv zeta. rewrite Sv.
 split;[exact R0|]. split;[exact R1|]. split;[exact L|]. split;[intros _;exact Ok|]. split;[exact Gv|].
 split;[exact (lin3e725_tag.emitted_tags d r (finalK k) Pl)|].
 revert Pos. generalize (lin3e659_bound.wideMarker d r (finalK k)). intros c Pos.
 split;[destruct c;[exact Logic.I|destruct fr;[exact Logic.I|exact Logic.I|left;reflexivity]]|].
 split;[intros _;destruct c;[lia|];destruct fr;(split;[reflexivity|discriminate])|].
 split;[rewrite Et;exact Bg|]. split;[exact Lo|lia].
Qed.

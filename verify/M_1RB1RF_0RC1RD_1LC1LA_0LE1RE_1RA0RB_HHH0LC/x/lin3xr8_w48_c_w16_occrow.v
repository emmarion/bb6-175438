(* lin3xr8_w48_c_w16_occrow: lin3w48_c_w16_occrow WITH THE BASE WIDTH A PARAMETER (class lin3xr8_width.Width). Written by work/lin3xr8/gen.py: only the items that depend on the width, text unchanged; the rest is imported from lin3w48_c_w16_occrow. *)
From L3 Require lin3e227_upper lin3e38_lvl lin3e40_w4 lin3e41_tow lin3e42_fast lin3e437_six lin3e554_source lin3e565_seed lin3e566_law lin3e570_row lin3e596_link lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e716_iter lin3e725_tag lin3e726_cap lin3e729_caller lin3e786_ready lin3e83_law lin3f10_guard lin3f26_base lin3h95_scale lin3h97_row lin3h97_scan lin3i12_keep lin3w11_rows lin3w12_guards lin3w12_rowg lin3w48_c_w12_level lin3xr8_w48_c_w12_level.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3e671_law.
Import ListNotations.
From L3 Require Import lin3e716_iter.
From L3 Require Import lin3e671_law.
From L3 Require Import lin3e668_law lin3e42_fast lin3f10_guard.
From L3 Require Import lin3e437_six lin3e554_source lin3e42_fast lin3e596_link lin3e653_start lin3e565_seed lin3e570_row lin3e725_tag.
From L3 Require Import lin3f26_base.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e671_law lin3e83_law.
From L3 Require Import lin3f10_guard lin3e659_bound lin3e716_iter.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e725_tag lin3e668_law.
From L3 Require Import lin3f26_base lin3e729_caller.
From L3 Require Import lin3e653_start.
Import ListNotations.
From L3 Require Import lin3e570_row lin3e659_bound lin3e729_caller lin3e716_iter lin3e725_tag lin3e566_law lin3e40_w4 lin3e653_start.
From L3 Require Import lin3e566_law lin3e596_link lin3w12_rowg.
From L3 Require lin3xr8_width.
From L3 Require Import lin3w48_c_w16_occrow.
Section WidthS.
Context {wdt:lin3xr8_width.Width}.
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
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Theorem row_twoG k X m M U : 7<=k -> pK k=X -> Z.of_nat (horizonX k)=U -> Z.of_nat m=M ->
 horizonX k<=lin3e668_law.finalCall (lin3e671_law.rootDate k) ->
 lin3xr8_w48_c_w12_level.cutT k 0 U M X=true -> lin3w48_c_w12_level.bigT k U=true ->
 forall fr,lin3w12_guards.freeAt 10 (secondD k,initialUpper k,horizonX k,m,returnFields (secondD k) (initialUpper k) (horizonX k)) (fr,3)
  (frontOf (lin3w48_c_w12_level.slotOf U),3).
Proof.
 intros K EX EU EM Jf T B fr.
 destruct (lin3xr8_w48_c_w12_level.cut_facts k 0 (horizonX k) m U M X K EX EU EM T) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & J).
 pose proof (lin3w11_rows.row_second k K) as R. pose proof (lin3w11_rows.row_paid k 0 _ _ (S h) K R H1) as Pd. rewrite <-Eh in Pd.
 destruct (lin3w48_c_w12_level.cut_marks k 0 _ _ (horizonX k) m h K R Eh H2 H3 Zr N J) as (Ma & Mb).
 destruct (lin3w48_c_w12_level.slot_at _ _ EU N) as (Sl & Es).
 assert (Bg:2*(8*k+64)<=horizonX k) by (unfold lin3w48_c_w12_level.bigT in B;apply Z.leb_le in B;clear - B EU;lia).
 exact (cut_twoG k m 10 fr _ _ K ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) Sl Es Jf J
   Bg Pd Ma Mb).
Qed.
End WidthS.

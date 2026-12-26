From L3 Require lin3e227_upper lin3e38_lvl lin3e40_w4 lin3e41_tow lin3e42_fast lin3e437_six lin3e554_source lin3e565_seed lin3e566_law lin3e570_row lin3e596_link lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e716_iter lin3e725_tag lin3e726_cap lin3e729_caller lin3e786_ready lin3e83_law lin3ex7_c_w12_level lin3ex7_pow lin3f10_guard lin3f26_base lin3h95_scale lin3h97_row lin3h97_scan lin3i12_keep lin3w11_rows lin3w12_guards lin3w12_rowg.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3e671_law.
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
From L3 Require Import lin3e437_six lin3e554_source lin3e42_fast lin3e596_link lin3e653_start lin3e565_seed lin3e570_row lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3f26_base.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e671_law lin3e83_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3f10_guard lin3e659_bound lin3e716_iter.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e725_tag lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
From L3 Require Import lin3f26_base lin3e729_caller.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3e659_bound lin3e729_caller lin3e716_iter lin3e725_tag lin3e566_law lin3e40_w4 lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3e566_law lin3e596_link lin3w12_rowg.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Open Scope nat_scope.
Lemma second_formG k m :
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 7<=k -> 2*(8*k+64)<=x -> x<=lin3e668_law.finalCall (lin3e671_law.rootDate k) -> x<m ->
 (tollL (dP d)<=rowPrice d r x)%Z ->
 wideMarker d r x+2<=x/2 -> 0<wideMarker d r (m-1) ->
 lin3h97_row.rowOK d r x /\ lin3h97_scan.guardsW d r x (x/2) (m-x) /\
 pricesFit d r m (savedCount d r x (x/2) (m-x)) /\
 savedCount d r x (x/2) (m-x)=wideMarker d r (m-1).
Proof.
 intros d r x K U0 J Jm Toll H0 Last.
 pose proof (computed_second k K) as X. fold x in X.
 pose proof (plain_second k K) as Pl. fold d r in Pl.
 destruct (lin3e726_cap.second_ready k K) as [V Rp]. fold d r in V,Rp.
 pose proof (proj1 (lin3h95_scale.second_lean d r k x K eq_refl (scale3_here k) (offset3_here k) Pl Rp U0)) as Cl.
 pose proof (proj2 (lin3e786_ready.second_ready k x (m-1) K X ltac:(lia))) as Rd. replace (S (m-1)) with m in Rd by lia.
 refine (lin3i12_keep.row_form d r 1 x m Pl Rp Cl _ ltac:(lia) ltac:(lia) Rd ltac:(cbn;lia) Toll
   (regular_paid3 k x (x-1) ltac:(lia) X ltac:(lia)) H0 Last).
 pose proof (proj1 (regPL k 2 ltac:(lia))) as F. change (976<=dP d) in F. lia.
Qed.
Theorem cut_twoG k m mg fr j s :
 let d:=secondD k in let r:=initialUpper k in let u:=horizonX k in
 7<=k -> rOK mg -> rOK (mg+1) -> s<=3 -> u=thirdDate j+s -> u<=lin3e668_law.finalCall (lin3e671_law.rootDate k) -> u<m -> 2*(8*k+64)<=u ->
 (tollL (dP d)<=rowPrice d r u)%Z -> wideMarker d r u+2<=u/2 -> 0<wideMarker d r (m-1) -> freeRow mg d r u m fr s.
Proof.
 intros d r u K R0 R1 S U Jf J Big Toll A Last.
 destruct (second_formG k m K Big Jf J Toll A Last) as (Ok & Gd & Pf & Sv).
 refine (cut_core mg d r u m fr j s R0 R1 (regA_PL k 2 ltac:(clear - K;lia)) (proj1 (proj2 (plain_second k K)))
   (lin3e40_w4.lamT_ge 1) S U J _ Ok Gd Pf Sv Last).
 intros i I. exact (lin3f26_base.second_early k i K (proj1 I) (proj2 I)).
Qed.
Theorem row_twoG k X m M U : 7<=k -> pK k=X -> Z.of_nat (horizonX k)=U -> Z.of_nat m=M ->
 horizonX k<=lin3e668_law.finalCall (lin3e671_law.rootDate k) ->
 lin3ex7_c_w12_level.cutT k 0 U M X=true -> lin3ex7_c_w12_level.bigT k U=true ->
 forall fr,lin3w12_guards.freeAt 10 (secondD k,initialUpper k,horizonX k,m,returnFields (secondD k) (initialUpper k) (horizonX k)) (fr,3)
  (frontOf (lin3ex7_c_w12_level.slotOf U),3).
Proof.
 intros K EX EU EM Jf T B fr.
 destruct (lin3ex7_c_w12_level.cut_facts k 0 (horizonX k) m U M X K EX EU EM T) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & J).
 pose proof (lin3w11_rows.row_second k K) as R. pose proof (lin3w11_rows.row_paid k 0 _ _ (S h) K R H1) as Pd. rewrite <-Eh in Pd.
 destruct (lin3ex7_c_w12_level.cut_marks k 0 _ _ (horizonX k) m h K R Eh H2 H3 Zr N J) as (Ma & Mb).
 destruct (lin3ex7_c_w12_level.slot_at _ _ EU N) as (Sl & Es).
 assert (Bg:2*(8*k+64)<=horizonX k) by (unfold lin3ex7_c_w12_level.bigT in B;apply Z.leb_le in B;clear - B EU;lia).
 exact (cut_twoG k m 10 fr _ _ K ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) Sl Es Jf J
   Bg Pd Ma Mb).
Qed.
End WidthS.

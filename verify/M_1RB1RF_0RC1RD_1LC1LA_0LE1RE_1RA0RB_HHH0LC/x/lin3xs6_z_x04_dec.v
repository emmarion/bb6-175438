(* lin3xs6_z_x04_dec: lin3x04_dec WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x04_dec. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e41_tow lin3e437_six lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e690_price lin3e695_law lin3e696_law lin3e699_guard lin3e714_train lin3xs6_z_e714_train lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3f01_guard lin3f18_sweep lin3f27_link lin3xs6_z_f27_link lin3f55_rows lin3xs6_z_f55_rows lin3f56_lean lin3f57_rear lin3xs6_z_f57_rear lin3f71_body lin3i22_rear lin3r_rules lin3v05_band lin3v06_coarse lin3v18_second lin3v19_floor lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3v23_unpaid lin3xs6_z_v23_unpaid lin3x04_lowrow lin3xs6_z_x04_lowrow.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e35_kap lin3e41_tow lin3e223_place lin3e659_bound lin3e671_law lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e695_law.
From L3 Require Import lin3e695_law lin3e671_law lin3f18_sweep.
From L3 Require Import lin3e668_law lin3e786_switch.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e696_law lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e787_stop lin3e699_guard lin3f01_guard.
From L3 Require Import lin3f01_guard lin3e659_bound lin3e714_train lin3xs6_z_e714_train lin3e696_law lin3e695_law lin3f18_sweep.
From L3 Require Import lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e653_start lin3e20_zone lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f18_sweep lin3f57_rear lin3xs6_z_f57_rear.
From L3 Require Import lin3f55_rows lin3xs6_z_f55_rows lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3f56_lean lin3f57_rear lin3xs6_z_f57_rear lin3e653_start.
From L3 Require Import lin3f71_body lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3x04_dec.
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
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation F1 := lin3f27_link.F1.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP lin3f27_link.midLow.
Theorem low_guard_dec n z :
 let k:=level n in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let x:=horizonX k in let m:=finalCall (lin3e671_law.rootDate k) in
 let v:=lin3v18_second.spentFields k in
 k=z+7 -> lowDec k ->
 lin3xs6_z_f55_rows.rowGuard2 21 d r2 (S x) (S m) v F1 (4*P+45) (limit P+P+2) /\ rowFront d r2 (S x) (S m) v F1=F1.
Proof.
 intros k P d r2 x m v Kz (X4 & Toll & T4 & Wx & Cl & Kp). fold d r2 x m in X4,T4,Wx,Cl,Kp.
 assert (K:7<=k) by lia.
 set (C:=lin3e671_law.rootDate k) in *.
 destruct (lin3v06_coarse.dates_digits n z Kz) as (_ & CH & _). cbv zeta in CH. fold k C in CH.
 destruct (lin3v05_band.top_facts k z Kz) as (HF & _). cbv zeta in HF.
 assert (C12:4*m<=C).
 { unfold m,lin3e668_law.finalCall. pose proof (Nat.div_mod_eq (C-12) 4) as Dv.
   revert Dv. generalize ((C-12)/4),((C-12) mod 4). intros. lia. }
 assert (EP:P=8*P0K k+16) by (unfold P,lin3e223_place.upperP,Pnx,PK;lia).
 assert (MP:m+4<=P) by (clear -C12 CH HF EP;lia).
 assert (Xm:x<m) by lia.
 pose proof (lin3v23_unpaid.low_grow k C K Xm) as LG. cbv zeta in LG. fold d r2 m x P in LG.
 assert (H2:forall a,a/2<=a) by (intro a;apply Nat.Div0.div_le_upper_bound;lia).
 pose proof (H2 x) as X2'. pose proof (H2 m) as M2'.
 destruct (lin3f71_body.body_rooms P (S (m-x)) (x/2) (m/2) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & Hi).
 assert (ML:(m-x)*(Pnx P+3)<=lin3f27_link.midLow d r2 (S x) (S m)).
 { unfold lin3f27_link.midLow. change (dP d) with (Pnx P). replace (S m-S x) with (S (m-x-1)) by lia.
   replace (S (m-x-1)) with (m-x) by lia. lia. }
 pose proof (Nat.mul_le_mono_r 4 (m-x) (Pnx P+3) T4) as M4.
 assert (Lo:Pnx (Pnx P)+37<=4*P+45+lin3f27_link.midLow d r2 (S x) (S m)).
 { revert ML M4. generalize (lin3f27_link.midLow d r2 (S x) (S m)),((m-x)*(Pnx P+3)). clearbody P. clear. unfold Pnx. intros. lia. }
 assert (Hi':limit P+P+2+lin3f27_link.rowGrow d r2 (S x) (S m)+3<=limit (Pnx P)).
 { revert Hi LG. generalize (lin3f27_link.rowGrow d r2 (S x) (S m)),(limit (Pnx P)),(limit P). clearbody P. clear. intros. lia. }
 assert (L64:64<=4*P+45) by (clear -EP;lia).
 exact (lin3xs6_z_x04_lowrow.low_row_guard2 k (4*P+45) (limit P+P+2) K X4 Toll Xm Wx Cl Kp L64 Lo Hi').
Qed.
Theorem child_step_two2_dec n0 z (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k C ->
 chooseStop k q=CrossTwo -> tailArith k q CrossTwo -> seedGap k ->
 rootFirst k C -> 12<=C -> C mod 4=2 -> C+3<=q ->
 lowDec k -> lin3v23_rows.childDec4 n z F1 ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU n z (19+4*q) (2*P+6) (2*PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU n z (19+4*q) (2*P+6) (2*PK k+4).
Proof.
 intros n k q P C Ek K4 Z1 Zc EP S2 RC Cs Ta Sg Rfi C12 CM Cq3 Ld Dec Start Nx.
 destruct (low_guard_dec n z Ek Ld) as (G & Fr). fold k P in G,Fr.
 destruct Ld as (X4 & Toll & T4 & _).
 assert (Ev:horizonX k mod 2=0).
 { pose proof (Nat.div_mod (horizonX k) 4 ltac:(lia)). pose proof (Nat.div_mod (horizonX k) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (horizonX k) 2 ltac:(lia)). lia. }
 rewrite <-Fr in Dec.
 assert (Xm:horizonX k<finalCall C) by (fold C in T4;clear -T4;lia).
 exact (lin3xs6_z_v23_unpaid.child_step_two2_unpaid n0 z _ _ src Ek K4 Z1 Zc EP S2 RC Cs Ta Sg Rfi C12 CM Cq3 Toll Ev
   Xm G (le_n _) (le_n _) Dec Start Nx).
Qed.

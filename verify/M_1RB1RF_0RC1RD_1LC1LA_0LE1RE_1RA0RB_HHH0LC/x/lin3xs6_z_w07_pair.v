(* lin3xs6_z_w07_pair: lin3w07_pair WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w07_pair. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e38_lvl lin3e40_w4 lin3e41_tow lin3e42_fast lin3e437_six lin3e525_tick lin3e554_source lin3e565_seed lin3e565_tail lin3e570_row lin3e653_start lin3e668_law lin3e671_law lin3e695_drop lin3e695_line lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e722_price lin3e725_tag lin3e726_lean lin3e726_paid lin3e727_after lin3e728_guard lin3e729_caller lin3e729_slots lin3e734_room lin3f10_guard lin3xs6_z_f10_guard lin3f17_row lin3xs6_z_f17_row lin3f26_base lin3f26_generic lin3f26_older lin3f27_link lin3xs6_z_f27_link lin3f71_body lin3f79_base lin3f80_f26_generic lin3xs6_z_f80_f26_generic lin3h97_link lin3xs6_z_h97_link lin3i06_rear lin3xs6_z_i06_rear lin3i24_link lin3xs6_z_i24_link lin3i43_slots lin3i49_form lin3xs6_z_i49_form lin3v05_band lin3v06_coarse lin3v17_child lin3xs6_z_v17_child lin3v22_second lin3xs6_z_v22_second.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e223_place lin3e525_tick lin3e671_law lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e695_drop.
From L3 Require Import lin3e671_law lin3f17_row lin3xs6_z_f17_row.
From L3 Require Import lin3e668_law lin3e42_fast lin3e722_price lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e437_six lin3e554_source lin3e42_fast lin3e653_start lin3e565_tail lin3e565_seed lin3e570_row lin3e714_train lin3xs6_z_e714_train lin3e725_tag lin3e722_price lin3e729_slots lin3e734_room.
From L3 Require Import lin3f26_base lin3e729_slots lin3f17_row lin3xs6_z_f17_row lin3f26_generic.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e525_tick lin3e671_law lin3e223_place lin3e35_kap.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e716_iter lin3e714_train lin3xs6_z_e714_train lin3f17_row lin3xs6_z_f17_row.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e725_tag lin3e668_law.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3e727_after lin3e728_guard lin3f26_older lin3f26_base lin3e729_slots lin3e729_caller lin3f26_generic lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e653_start lin3e20_zone lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3e570_row lin3e695_drop lin3f27_link lin3xs6_z_f27_link lin3f26_generic lin3e729_caller lin3e716_iter lin3e725_tag lin3e40_w4 lin3e695_line lin3e653_start lin3e565_tail.
From L3 Require Import lin3f71_body lin3e725_tag lin3f27_link lin3xs6_z_f27_link lin3e695_line lin3e726_lean lin3e726_paid lin3f26_older lin3v17_child lin3xs6_z_v17_child.
From L3 Require Import lin3w07_pair.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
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
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt rowPrice lin3e227_upper.tollL rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Definition bodyGuardP mg d r u t (y g:N) lo hi :=
 let P:=dP d in let h:=u/2 in
 rOK mg /\ rOK (mg+2) /\ 128<=P /\ linedUp d /\ paidOK d r u /\ midOK d r u /\ leanOK d r u /\
 row_guards d r u h t /\ savedCount d r u h t<=h /\
 lin3h97_link.pairOK P y g /\
 64<=lo /\ Z.to_nat (mg-536870912)+(Pnx P+36)<=lo+t*(P+3) /\ hi+t*(P+3)+h+3*P+14<=limit P.
Theorem body_link_pair mg d r u a nn y g f lo hi q s :
 let P:=dP d in let t:=S a in
 bodyGuardP mg d r u t y g lo hi -> lo<=q<=hi -> lin3xs6_z_f17_row.rowAt mg P f q 3 s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+2) (Pnx P) lin3f27_link.F1 q' e /\
  q+t*(P+3)<=q'<=q+t*(P+3)+u/2+3*P+10 /\
  forall T,den (rearAfter d r u (u/2) t (slotRuns P (nn,sixGap P,Some y,Some g) T)) 0inf=obj (den T 0inf).
Proof.
 intros P t G Q H. unfold bodyGuardP in G. cbv zeta in G. fold P in G.
 destruct G as (R0 & R2 & L & Ln & Hp & Hm & He & Gd & Sv & Bg & Lo & Mid & Hi).
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct (lin3xs6_z_f80_f26_generic.row_rewind_c d r u L Ln Hp Hm He mg u (u/2) t R1 (le_n u) Gd f q s ltac:(lia)
   ltac:(fold P;destruct f;lia) H) as (o2 & l2 & e2 & y0 & Run2 & M2 & Sz & D2).
 fold P in Sz. unfold t in Sz at 3. cbv iota in Sz. unfold t in M2. cbv iota in M2.
 destruct (lin3xs6_z_i24_link.pair_plain mg P y g y0 e2 R0 L Bg ltac:(destruct f;lia) ltac:(destruct f;lia) M2)
   as (o & l & e & Run & M & D).
 do 3 eexists. exists (y0+3*P+7).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run)|].
 split.
 - refine (lin3xs6_z_i06_rear.margin_mono (mg+1) (mg+2) _ _ _ _ _ _ _ (lin3f27_link.p4_nonneg _) M).
   unfold rOK in R0. lia.
 - split;[destruct f;lia|].
   intro T. rewrite D2. change (slotRuns P (nn,sixGap P,Some y,Some g) T) with (trailRuns [sixGap P] (runsA P (Some y) (runsB P (Some g) T))). rewrite D. reflexivity.
Qed.
Theorem second_pair_guard k C lo hi :
 let P2:=Pnx (upperP k) in let d:=secondD k in let r2:=initialUpper k in
 let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 7<=k -> twoGuards k C -> x mod 4=0 ->
 64<=lo -> Pnx P2+36<=lo+T*(P2+3) -> hi+T*(P2+3)+x/2+3*P2+14<=limit P2 ->
 exists nn y g,returnFields d r2 x=(nn,sixGap P2,Some y,Some g) /\ bodyGuardP 21 d r2 x T y g lo hi.
Proof.
 intros P2 d r2 m x T K Gd D Lo Mid Hi.
 pose proof (plain_second k K) as Pl. fold d r2 in Pl.
 pose proof (lin3e734_room.old_enough k K) as Old. fold x in Old.
 assert (Rg:RegA (dP d)) by exact (regA_PL k 2 ltac:(lia)).
 set (j:=thirdLength x).
 assert (Y:x=thirdDate j+3).
 { pose proof (third_tail x ltac:(lia)) as T0. pose proof (Nat.div_mod x 4 ltac:(lia)).
   unfold j,thirdDate in *. lia. }
 assert (Pay:forall i,1<=i<thirdDate j+3 -> earlyPrice (dP d) (rowPrice d r2 i)).
 { intros i I. apply (lin3f26_base.second_early k i K);[lia|]. fold x. lia. }
 destruct (lin3i49_form.slot_pair d r2 j Rg (proj1 (proj2 Pl)) (lin3e40_w4.lamT_ge 1) Pay) as [OK _].
 pose proof (lin3i49_form.ret_cut d r2 j 3 ltac:(lia)) as E.
 rewrite (lin3i43_slots.fields_pair d r2 j (lin3e40_w4.lamT_ge 1)),<-Y in E.
 rewrite <-Y,E in OK. destruct OK as (_ & _ & W).
 change (dP d) with P2 in *.
 do 3 eexists. split;[exact E|].
 unfold bodyGuardP. cbv zeta. change (dP d) with P2 in *.
 split;[unfold rOK;lia|]. split;[unfold rOK;lia|].
 split. { pose proof (proj1 (regPL k 2 ltac:(lia))) as F. change (976<=P2) in F. lia. }
 split;[exact (second_lined k K)|].
 split. { intros v y h0 P0 x0 V. exact (second_paid_end k v y K V). }
 split. { intros v y p h0 P0 x0 V. exact (second_lean_middle k v y p K V). }
 split. { intros v y h0 P0 x0 D0 g V. exact (second_lean_end k v y K V). }
 split;[exact Gd|]. split;[exact (second_saved_le k x (x/2) T Gd)|].
 split;[exact W|lia].
Qed.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Theorem child_second_any n z :
 let k:=level n in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let x:=horizonX k in
 let v:=returnFields d r2 x in
 k=z+7 -> secondEnds0 n -> childSecond n (21+botMg v)%Z (botFront lin3f27_link.FE v).
Proof.
 intros k C P d r2 x v Kz (T5 & EF).
 set (m:=finalCall C). set (T:=S (m-x)).
 assert (K:7<=k) by lia.
 destruct (lin3e668_law.final_bounds k C K (lin3e671_law.root_date k K)) as [XF _]. cbv zeta in XF. fold x C m in XF.
 destruct (lin3v06_coarse.dates_digits n z Kz) as (_ & CH & _). cbv zeta in CH. fold k C in CH.
 destruct (lin3v05_band.top_facts k z Kz) as (HF & _). cbv zeta in HF.
 assert (C12:4*m<=C).
 { unfold m,lin3e668_law.finalCall. pose proof (Nat.div_mod_eq (C-12) 4) as Dv.
   revert Dv. generalize ((C-12)/4),((C-12) mod 4). intros. lia. }
 assert (EP:P=8*P0K k+16) by (unfold P,lin3e223_place.upperP,Pnx,PK;lia).
 assert (MP:m<=P) by (clear -C12 CH HF EP;lia).
 assert (H2:forall a,a/2<=a) by (intro a;apply Nat.Div0.div_le_upper_bound;lia).
 pose proof (H2 x) as X2'. pose proof (H2 m) as M2'.
 fold k C m x in T5.
 destruct (lin3f71_body.body_rooms P T (x/2) (m/2) T5 ltac:(unfold T;clear -XF MP C12 CH HF EP;lia) ltac:(clear -XF MP X2';lia) ltac:(clear -MP M2';lia)) as (A & B & E).
 pose proof (lin3e728_guard.two_ends k C K (lin3e671_law.root_date k K) EF) as Gd.
 destruct (Nat.eq_dec (x mod 4) 0) as [D|D].
 - destruct (second_pair_guard k C _ _ K Gd D A B E) as (nn & y & g & Ev & Bg).
   fold d r2 x in Ev. unfold v. rewrite Ev.
   unfold childSecond. cbv zeta. fold k C P d r2 x m. rewrite Ev.
   change (21+botMg (nn,sixGap (Pnx P),Some y,Some g))%Z with (21+2)%Z.
   change (botFront lin3f27_link.FE (nn,sixGap (Pnx P),Some y,Some g)) with lin3f27_link.F1.
   split;[unfold rOK;lia|].
   intros q s Q M.
   destruct (body_link_pair 21 d r2 x (m-x) nn y g true _ _ q s Bg Q M) as (o1 & l1 & e1 & y1 & Run1 & M1 & W1 & D1).
   exists o1,l1,e1,y1. split;[exact Run1|]. split;[exact M1|]. split;[exact W1|exact D1].
 - exact (child_second_fee n (lin3xs6_z_v22_second.second_body_guard_any k C _ _ K Gd D A B E)).
Qed.

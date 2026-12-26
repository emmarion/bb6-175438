From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e108_l1 lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e35_kap lin3e38_lvl lin3e40_w4 lin3e41_tow lin3e42_fast lin3e437_six lin3e525_tick lin3e548_cut lin3e554_source lin3e565_seed lin3e565_tail lin3e566_core lin3e570_row lin3e573_order lin3e594_prefix lin3e653_start lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_head lin3e665_early lin3e668_law lin3e671_law lin3e675_zero lin3e690_price lin3e695_drop lin3e695_law lin3e695_line lin3e695_low lin3e696_law lin3e699_guard lin3e714_train lin3e716_iter lin3e716_rear lin3e717_paid lin3e718_object lin3e722_price lin3e725_tag lin3e726_cap lin3e726_lean lin3e726_paid lin3e728_guard lin3e729_caller lin3e729_slots lin3e734_room lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3e93_sweep lin3e9_unit lin3f10_guard lin3f17_item lin3f17_row lin3f20_seed lin3f26_base lin3f27_fold lin3f27_link lin3f40_pay lin3f54_fee lin3f56_shape lin3f71_body lin3f79_base lin3f80_f26_generic lin3i22_rear lin3i43_slots lin3i49_form lin3r_rules lin3v04_band lin3v05_band lin3v06_coarse lin3v19_floor lin3v19_hbot lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3w14_loose lin3w14_rewind lin3w14_stop lin3w24_slot lin3x04_site lin3x04_step.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e108_l1 lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e663_drift lin3e671_law lin3e714_train lin3e716_rear lin3e717_paid lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker.
From L3 Require Import lin3e718_object lin3e594_prefix lin3e716_iter lin3e695_drop lin3e548_cut lin3e663_rate lin3e664_head lin3e695_law lin3e695_low lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e718_object lin3f17_item lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt wideMarker.
From L3 Require Import lin3e717_paid lin3e695_law lin3e671_law lin3f17_item lin3f17_row lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt wideMarker.
From L3 Require Import lin3e668_law lin3e42_fast lin3e722_price lin3e786_switch lin3f10_guard lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e437_six lin3e554_source lin3e42_fast lin3e653_start lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e714_train lin3e725_tag lin3e722_price lin3e729_slots lin3e734_room lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper p4 lin3e111_marg.BQ.
From L3 Require Import lin3f26_base lin3e729_slots lin3e718_object lin3f17_item lin3f17_row lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e525_tick lin3e696_law lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e787_stop lin3e699_guard lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3f10_guard lin3e659_bound lin3e716_iter lin3e714_train lin3f17_row lin3e696_law lin3e695_law lin3e716_rear lin3f20_seed lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e725_tag lin3e786_switch lin3e668_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
From L3 Require Import lin3f17_row lin3e728_guard lin3f26_base lin3e729_slots lin3e729_caller lin3f27_link lin3f27_fold lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e20_zone lin3e785_join lin3e756_wide lin3f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3f54_fee lin3f56_shape lin3e570_row lin3e695_drop lin3f27_link lin3e659_bound lin3e729_caller lin3e716_iter lin3e675_zero lin3e725_tag lin3e40_w4 lin3e663_drift lin3e663_rate lin3e695_line lin3f27_fold lin3e653_start lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice tollL rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3f71_body lin3e725_tag lin3f40_pay lin3f27_link lin3f54_fee lin3e695_line lin3e726_lean lin3e726_paid lin3v19_hbot.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Section Last.
Variables (d:ldat) (r:Z) (u0:nat).
Hypothesis Hreg:128<=dP d.
Hypothesis Hlined:linedUp d.
Hypothesis Hpaid:paidOK d r u0.
Hypothesis Hmid:midOK d r u0.
Hypothesis Hend:leanOK d r u0.
Lemma row_last mg u m q s :
 let h:=wideMarker d r u in let P:=dP d in
 (1<=mg)%Z -> u0<=u -> 0<h -> canKeep d r u m -> pricesFit d r u m ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 lin3f17_row.rowAt mg P false q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  (frontAt mg P FE (q+P+3+(m-h)) e \/ frontAt mg P FV (S (q+P+3+(m-h))) e) /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros h P R U H Keep G Q V A.
 pose proof Keep as (_ & Fit & F & X & _). unfold lin3e675_zero.fitsRow in Fit. cbv zeta in Fit. fold h in Fit.
 destruct (Z_le_gt_dec (tollL P) (valueAt d r u h)) as [Pay|Lean].
 - assert (Cost:Z.leb (tollL (dP d)) (valueAt d r u h)=true) by (apply Z.leb_le;exact Pay).
   destruct (Nat.lt_ge_cases h m) as [Lt|Ge].
   + destruct (lin3f80_f26_generic.row_paid_c d r u0 Hreg Hpaid mg false u m q s R U H Lt G Q V Pay A)
       as (obj & len & e & Run & M & I).
     rewrite Nat.add_0_r in M. exists obj,len,e. split;[exact Run|]. split;[left;exact M|].
     intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
   + assert (Em:h=m) by (destruct Fit as [J|[J _]];lia).
     pose proof (Hpaid u (q+P+1) U H ltac:(fold P;lia) Pay) as E.
     destruct (lin3f17_item.paid_train mg _ _ R (lin3f17_row.rowK_ok false) P q s Hreg Q ltac:(lia) A) as (a & Tr & Va).
     destruct (lin3f20_seed.unit_alone mg P false s a _ _ (q+P+1) R Hreg ltac:(lia) ltac:(lia) E Tr Va) as (v & O & M).
     do 2 eexists. exists v. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|].
     split;[right|].
     * replace (S (q+P+3+(m-h))) with (3+(q+P+1)) by lia. exact M.
     * intro B. unfold putRear. fold h. rewrite Cost.
       destruct (lin3f80_f26_generic.row_remaining d r u m h G) as [Len _].
       unfold remainderAt. rewrite (proj1 (length_zero_iff_nil _) ltac:(rewrite Len;lia)).
       unfold paidRear. fold P. rewrite (view_unit [sixGap P] P _ (trailRuns [] B) ltac:(lia)). reflexivity.
 - assert (Cost2:(valueAt d r u h<tollL P)%Z) by lia.
   assert (Cost:Z.leb (tollL (dP d)) (valueAt d r u h)=false) by (apply Z.leb_gt;exact Cost2).
   assert (Lt:h<m).
   { destruct Fit as [J|[_ J]];[exact J|]. exfalso. unfold lin3e664_head.pays in J. cbv zeta in J. fold h P in J. lia. }
   pose proof (proj2 (aligned_drop d _ Hlined X (conj F Cost2))) as D.
   destruct (lin3f80_f26_generic.row_remaining d r u m (S h) G) as [Len T].
   destruct (Nat.eq_dec (S h) m) as [Em|Ne].
   + set (p:=fall d (valueAt d r u h)) in *. set (x:=valueAt d r u h) in *.
     assert (E:(AP P<x<tollL P)%Z) by exact (conj F Cost2).
     set (j:=P-p-1).
     assert (Fp:1<=p<P) by exact (proj1 D).
     pose proof (Hmid u (S (S q+j)) p U ltac:(fold P;unfold j;lia) (proj2 E) D) as Gm.
     destruct (Hend u (q+P+2) U ltac:(fold P;lia) E) as [Z0 Out].
     set (t:=Z.to_N (3*(tollL P-x)+14)).
     assert (Z1:(Z.of_N (t-2)%N<=64*p4 P)%Z) by (unfold t;fold h P x in Z0;lia).
     assert (Z4:(4<=Z.of_N (t-2)%N)%Z) by (unfold t;lia).
     destruct (lin3f17_item.lean_train mg _ _ R (lin3f17_row.rowK_ok false) P p q s t Hreg Fp Q ltac:(lia) A Z4 Z1 Gm)
       as (a & Tr & Va).
     fold j in Tr.
     destruct (lin3f20_seed.unit_alone mg P false s a _ _ (q+P+2) R Hreg ltac:(lia) ltac:(lia) Out Tr Va) as (v & O & M).
     do 2 eexists. exists v. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|].
     split;[right|].
     * replace (S (q+P+3+(m-h))) with (3+(q+P+2)) by lia. exact M.
     * intro B. unfold putRear. fold h x. rewrite Cost. fold p.
       unfold remainderAt. rewrite (proj1 (length_zero_iff_nil _) ltac:(rewrite Len;lia)).
       match type of Out with endBounds _ _ ?g =>
         change (leanRear d r u h p (trailRuns [] B)) with
           (trailRuns (sixGap P::leanGs p j t) (runsA p (Some g) (trailRuns [] B))) end.
       rewrite (view_unit (sixGap P::leanGs p j t) p _ (trailRuns [] B) ltac:(lia)). reflexivity.
   + set (gs:=skipn (S h) (passGaps d r u m)) in *.
     destruct (lin3f80_f26_generic.row_lean_c d r u0 Hreg Hmid Hend mg false u q s (fall d (valueAt d r u h)) gs R U ltac:(lia) T Q
       ltac:(fold h P;lia) (conj F Cost2) D A) as (obj & len & e & Run & M & I).
     exists obj,len,e. split;[exact Run|]. split.
     * left. replace (q+P+3+(m-h)) with (q+P+4+length gs+0) by (rewrite Len;lia). exact M.
     * intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
Qed.
Definition layersOK u m t :=
 let h:=wideMarker d r u in
 0<h /\ h<=m /\ canKeep d r u m /\ pricesFit d r u m /\ lin3f80_f26_generic.row_guards d r (S u) h t.
Lemma guards_saved u m t : lin3f80_f26_generic.row_guards d r u m t -> savedCount d r u m t<=m.
Proof.
 induction t as [|t IH];intro S0;[exact (le_n _)|].
 pose proof (proj1 (proj2 (S0 t ltac:(lia)))) as X.
 specialize (IH (fun a J=>S0 a ltac:(lia))). cbn [savedCount]. lia.
Qed.
Theorem row_rewind_any mg u m t (f:bool) w s :
 let P:=dP d in
 (1<=mg)%Z -> u0<=u -> layersOK u m (S t) ->
 64<=w -> w+S (S t)*(P+3)+m+1+(if f then 1 else 0)<=limit P ->
 lin3f17_row.rowAt mg P f w 3 s ->
 exists obj len e y,lin3f79_base.StepOKL s obj len e /\
  (frontAt mg P FE y e \/ frontAt mg P FV (S y) e) /\
  w+S (S t)*(P+3)<=y<=w+S (S t)*(P+3)+m+(if f then 1 else 0) /\
  forall B,den (rearAfter d r u m (S (S t)) B) 0inf=obj (den B 0inf).
Proof.
 intros P R U (H & Hm & Keep & Fit & Sw) Q L A. set (h:=wideMarker d r u) in *.
 pose proof (guards_saved _ _ _ Sw) as Sv.
 rewrite Nat.mul_succ_l in L.
 destruct (lin3f80_f26_generic.row_rewind_c d r u0 Hreg Hlined Hpaid Hmid Hend mg (S u) h (S t) R ltac:(lia) Sw f w s Q
   ltac:(fold P;lia) A) as (o1 & l1 & e1 & y1 & Run1 & Rw & Y & I1). fold P in Rw,Y. cbv iota in Rw,Y.
 destruct (row_last mg u m y1 e1 R U H Keep Fit ltac:(lia) ltac:(fold h P;lia) Rw) as (o2 & l2 & e2 & Run2 & End & I2).
 fold h P in End.
 exists (fun x=>o1 (o2 x)),(l1+l2),e2,(y1+P+3+(m-h)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split;[rewrite Nat.mul_succ_l;lia|].
 intro B. rewrite lin3w14_rewind.rear_shift. fold h. rewrite I1,I2. reflexivity.
Qed.
End Last.
Theorem body_any mg d r u a v (f:bool) lo hi q s :
 let P:=dP d in let t:=S (S a) in
 rOK mg -> rOK (mg+2) -> 128<=P -> linedUp d -> paidOK d r u -> midOK d r u -> leanOK d r u ->
 layersOK d r u (u/2) (S a) -> lin3w24_slot.slotOK P v ->
 64<=lo -> Pnx P+36<=lo+t*(P+3) -> hi+t*(P+3)+u/2+3*P+14<=limit P ->
 lo<=q<=hi -> lin3f17_row.rowAt mg P f q 3 s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (botFront FE v) q' e /\
  q+t*(P+3)<=q'<=q+t*(P+3)+u/2+3*P+10 /\
  forall T,den (rearAfter d r u (u/2) t (slotRuns P v T)) 0inf=obj (den T 0inf).
Proof.
 intros P t R0 R2 L Ln Hp Hm He Ly Sl Lo Mid Hi Q H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct (row_rewind_any d r u L Ln Hp Hm He mg u (u/2) a f q s R1 (le_n u) Ly ltac:(lia)
   ltac:(fold P t;destruct f;lia) H) as (o2 & l2 & e2 & y & Run2 & End & Sz & D2).
 fold P t in End,Sz,D2.
 assert (B:exists o l e q',lin3f79_base.StepOKL e2 o l e /\
   frontAt (mg+botMg v) (Pnx P) (botFront FE v) q' e /\ y<=q'<=y+3*P+9 /\
   forall T,den (slotRuns P v T) 0inf=o (den T 0inf)).
 { destruct End as [M|M].
   - exact (lin3w24_slot.slot_from_E mg P v y e2 R0 R2 L Sl ltac:(lia) ltac:(destruct f;lia) M).
   - exact (lin3w24_slot.slot_from_V mg P v y e2 R0 R2 L Sl ltac:(lia) ltac:(destruct f;lia) M). }
 destruct B as (o & l & e & q' & Run & M & W & D).
 do 3 eexists. exists q'.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run)|].
 split;[exact M|]. split;[destruct f;lia|].
 intro T. rewrite D2,D. reflexivity.
Qed.
Definition endsPaid k C :=
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 2<=x/2 /\ (tollL (dP d)<=valueAt d r x (x/2))%Z /\ (valueAt d r (finalCall C) 0<=AP (dP d))%Z.
Theorem second_layers k C :
 let x:=horizonX k in
 7<=k -> lin3e548_cut.firstOver k C -> endsPaid k C -> 1<=finalCall C-x ->
 layersOK (secondD k) (initialUpper k) x (x/2) (finalCall C-x).
Proof.
 intros x K F (A & B & E) Tp. fold x in A,B.
 set (m:=finalCall C) in *.
 set (d:=secondD k) in *. set (r:=initialUpper k) in *.
 pose proof (proj1 (lin3e668_law.final_bounds k C K F)) as Bound. cbv zeta in Bound. fold x m in Bound.
 pose proof (lin3e653_start.computed_second k K) as X. destruct (lin3e726_cap.second_ready k K) as [V Rap].
 assert (At:(AP (dP d)<tollL (dP d))%Z) by exact (proj1 (proj2 (proj2 (proj2 (proj2 Rap))))).
 destruct (lin3e663_drift.reached_bar d r x (x/2) (le_n _) ltac:(lia)) as [U L].
 assert (Fit:lin3e675_zero.fitsRow d r x (x/2)).
 { unfold lin3e675_zero.fitsRow. cbv zeta. destruct (Nat.eq_dec (wideMarker d r x) (x/2)) as [Q|Q];[right|left;lia].
   split;[lia|]. unfold lin3e664_head.pays. cbv zeta. rewrite Q. exact B. }
 pose proof (Nat.Div0.mul_div_le x 2).
 pose proof (lin3e716_iter.keep_later d r x (x/2) 1 V eq_refl Rap (lin3e665_early.later_second k x K X) ltac:(lia)
    Fit U (lin3e695_low.second_marks k x K X)) as Next.
 assert (Pos:forall a,x+a<=m -> 0<wideMarker d r (x+a)).
 { intros a J. pose proof (proj1 (proj2 (proj2 (Next a)))) as G. unfold forced in G.
   destruct (wideMarker d r (x+a)) eqn:Z;[|lia].
   pose proof (lin3e573_order.mark_order d r (x+a) 0 m 0 (proj1 V) (proj1 (proj2 (proj2 V)))
     ltac:(lia) ltac:(lia) ltac:(lia) (le_n _)). lia. }
 unfold layersOK. pose proof (Next 0) as N0. cbn [savedCount] in N0. rewrite Nat.add_0_r in N0.
 split;[specialize (Pos 0 ltac:(lia));rewrite Nat.add_0_r in Pos;exact Pos|]. split;[exact L|].
 split;[exact N0|]. split;[exact (lin3e728_guard.original_tags k K)|].
 intros a J. cbv zeta. rewrite <-(lin3w14_rewind.saved_shift d r x (x/2) a).
 replace (S x+a) with (x+S a) by lia.
 pose proof (Pos (S a) ltac:(lia)) as Z.
 split;[exact Z|]. split;[|split;[exact (Next (S a))|]].
 - cbn [savedCount].
   pose proof (proj2 (lin3e663_drift.next_bar d r (x+a) 1 (proj1 V) (proj1 (proj2 (proj2 V)))
     eq_refl (proj1 (proj2 (proj2 (Next a)))))) as D.
   change (retreat 1) with 73 in D. rewrite (Nat.add_succ_r x a) in Z |- *. lia.
 - cbn [savedCount]. rewrite Nat.add_succ_r. exact (lin3e725_tag.emitted_tags d r (x+a) (lin3e725_tag.plain_second k K)).
Qed.
Definition secondEndsP n : Prop :=
 let k:=level n in let C:=lin3e671_law.rootDate k in let m:=finalCall C in let x:=horizonX k in
 5<=S (m-x) /\ endsPaid k C.
Theorem second_slot k :
 let d:=secondD k in let r2:=initialUpper k in let x:=horizonX k in
 7<=k -> lin3w24_slot.slotOK (dP d) (returnFields d r2 x).
Proof.
 intros d r2 x K.
 pose proof (plain_second k K) as Pl. fold d r2 in Pl.
 pose proof (lin3e734_room.old_enough k K) as Old. fold x in Old.
 assert (Rg:RegA (dP d)) by exact (regA_PL k 2 ltac:(lia)).
 pose proof (third_tail x ltac:(lia)) as T0. pose proof (Nat.div_mod x 4 ltac:(lia)) as Dv.
 pose proof (Nat.mod_upper_bound x 4 ltac:(lia)) as Mb.
 assert (Cs:x mod 4=0 \/ x mod 4=1 \/ x mod 4=2 \/ x mod 4=3) by lia.
 destruct Cs as [D|[D|[D|D]]].
 - right. set (j:=thirdLength x).
   assert (Y:x=thirdDate j+3) by (unfold j,thirdDate in *;lia).
   assert (Pay:forall i,1<=i<thirdDate j+3 -> earlyPrice (dP d) (rowPrice d r2 i)).
   { intros i I. apply (lin3f26_base.second_early k i K);[lia|]. fold x. lia. }
   destruct (lin3i49_form.slot_pair d r2 j Rg (proj1 (proj2 Pl)) (lin3e40_w4.lamT_ge 1) Pay) as [OK _].
   pose proof (lin3i49_form.ret_cut d r2 j 3 ltac:(lia)) as E.
   rewrite (lin3i43_slots.fields_pair d r2 j (lin3e40_w4.lamT_ge 1)),<-Y in E.
   rewrite <-Y,E in OK. destruct OK as (_ & _ & G).
   do 3 eexists. split;[exact E|exact G].
 - left. assert (Y:x=thirdDate (thirdLength x)) by (unfold thirdDate in *;lia).
   refine (lin3f56_shape.bot_none d r2 x _ Rg (proj1 (proj2 Pl)) (lin3e40_w4.lamT_ge 1) Y _).
   intros i I. apply (lin3f26_base.second_early k i K);[unfold localDate in I;lia|]. fold x. clear -I. lia.
 - left. assert (Y:x=S (thirdDate (thirdLength x))) by (unfold thirdDate in *;lia).
   destruct (lin3f54_fee.phase_one_guard d r2 x FE Rg (proj1 (proj2 Pl)) (lin3e40_w4.lamT_ge 1) Y) as [G _].
   { intros i I. apply (lin3f26_base.second_early k i K);[unfold localDate in I;lia|].
     fold x. clear -I Y. unfold localDate,thirdDate in *. lia. }
   exact (G ltac:(discriminate)).
 - left. assert (Y:x=S (S (thirdDate (thirdLength x)))) by (unfold thirdDate in *;lia).
   refine (lin3f56_shape.bot_word d r2 x Rg (proj1 (proj2 Pl)) (lin3e40_w4.lamT_ge 1) Y _).
   intros i I. apply (lin3f26_base.second_early k i K);[unfold localDate in I;lia|]. fold x. clear -I. lia.
Qed.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Theorem child_second_tight n z f :
 let k:=level n in
 let d:=secondD k in let r2:=initialUpper k in let x:=horizonX k in
 let v:=returnFields d r2 x in
 k=z+7 -> secondEndsP n -> lin3v23_head.childSecondF n f (21+botMg v)%Z (botFront FE v).
Proof.
 intros k d r2 x v Kz (T5 & EF).
 set (C:=lin3e671_law.rootDate k) in *. set (P:=upperP k).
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
 assert (Dt:m-x=S (m-x-1)) by lia.
 pose proof (second_layers k C K (lin3e671_law.root_date k K) EF ltac:(fold m x;lia)) as Ly.
 fold d r2 m x in Ly. rewrite Dt in Ly.
 assert (ET:T=S (S (m-x-1))) by (unfold T;lia).
 pose proof (second_slot k K) as Sl. fold d r2 x in Sl.
 assert (P8:128<=Pnx P) by (unfold Pnx;pose proof (proj1 (regPL k 1 ltac:(lia))) as F0;change (976<=P) in F0;lia).
 unfold lin3v23_head.childSecondF. cbv zeta. fold k C P d r2 x m v.
 split;[pose proof (botMg_bound v);unfold rOK;lia|].
 intros q s Q M. fold T. rewrite ET in B,E |- *.
 destruct (body_any 21 d r2 x (m-x-1) v f _ _ q s ltac:(unfold rOK;lia) ltac:(unfold rOK;lia) P8 (second_lined k K)
   ltac:(intros v0 y h0 P0 x0 V;exact (second_paid_end k v0 y K V))
   ltac:(intros v0 y p h0 P0 x0 V;exact (second_lean_middle k v0 y p K V))
   ltac:(intros v0 y h0 P0 x0 D0 g V;exact (second_lean_end k v0 y K V))
   Ly Sl A B E Q M) as (o1 & l1 & e1 & y1 & Run1 & M1 & W1 & D1).
 exists o1,l1,e1,y1. split;[exact Run1|]. split;[exact M1|]. split;[exact W1|exact D1].
Qed.
Local Opaque lin3e668_law.finalCall lin3e223_place.upperP.
Theorem child_step_gen4T n0 z mode hh rc cb (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 let v:=returnFields (secondD k) (initialUpper k) (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z -> 33<=cb<=4*PK k+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k (lin3e671_law.rootDate k) ->
 lin3x04_site.siteLaw n mode -> childStopH n mode hh cb -> childRootH n rc cb -> secondToll k=true ->
 secondEndsP n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z hh rc cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z hh rc cb.
Proof.
 intros n k q v Ek K4 Z1 Zc C0 Hh EP S2 RC Law Pass Root St SE Dec Start Nx.
 assert (K7:7<=k) by lia.
 pose proof (child_second_tight n z true Ek SE) as Sec.
 pose proof (lin3v23_rows.head_std n mode hh rc cb _ _ K7 C0 Pass Root St Sec) as Head.
 pose proof (botMg_bound v) as B.
 pose proof (lin3v23_low.low_floorR lin3v23_rows.lowaS lin3v23_rows.lowbS n z hh cb Ek ltac:(fold k q;lia)) as LF.
 pose proof (lin3v23_rows.child_rows_dec4 lin3v23_rows.lowaS lin3v23_rows.lowbS n z hh cb (21+botMg v)%Z (botFront FE v) Ek ltac:(lia) LF Zc Dec) as Rows.
 pose proof (proj2 (proj1 (proj2 Root))) as Rc. cbv zeta in Rc.
 exact (lin3x04_step.child_step_sizedL _ _ n0 z mode hh rc cb _ _ _ _ src Ek K4 Z1 (proj2 C0) ltac:(unfold k,n in *;lia) Hh EP S2 RC Law
   Head Rows Start Nx).
Qed.
Theorem child_step_merge3_tight n0 z (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let v:=returnFields (secondD k) (initialUpper k) (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k C ->
 lin3v04_band.fullBand k q -> ~lin3w14_stop.tightRoot k ->
 rootFirst k C -> 12<=C -> C mod 4=3 -> C+3<=q -> secondToll k=true ->
 secondEndsP n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (20+4*q) (3*P+7) (3*PK k+8) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (20+4*q) (3*P+7) (3*PK k+8).
Proof.
 intros n k q P C v Ek K4 Z1 Zc EP S2 RC B Nt Rfi C12 C2 Cq3 St SE Dec Start Nx.
 assert (K7:7<=k) by lia. pose proof (lin3x04_step.pk_big k K7) as PKb.
 assert (C0:33<=3*PK k+8<=4*PK k+9) by lia. assert (C1:32<=3*PK k+8) by lia.
 assert (Hh:8*q+36<=2*(20+4*q)<=8*q+42) by lia.
 pose proof (lin3x04_site.site_law_merge n K7 K4 B) as Law.
 exact (child_step_gen4T n0 z MergeTwo (20+4*q) (3*P+7) (3*PK k+8) src Ek K4 Z1 Zc C0 Hh EP S2 RC Law
   (lin3w14_loose.child_stop_merge_loose n z Ek K4 B Rfi Nt) (child_root_threeH n (3*PK k+8) K7 C1 Rfi C12 C2 Cq3) St SE Dec Start Nx).
Qed.

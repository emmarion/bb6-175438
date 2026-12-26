From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3w24_tight lin3xt0_visit lin3xe5_cut lin3e318_three lin3e331_unit lin3e695_turn lin3e39_inst lin3e570_block lin3f59_rows lin3w07_rows lin3w07_rowp lin3e766_roll lin3h97_row lin3f55_rows lin3b2_rle lin3e108_l1 lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e35_kap lin3e38_lvl lin3e40_w4 lin3e41_tow lin3e42_fast lin3e437_six lin3e525_tick lin3e548_cut lin3e554_source lin3e565_seed lin3e565_tail lin3e566_core lin3e570_row lin3e573_order lin3e594_prefix lin3e653_start lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_head lin3e665_early lin3e668_law lin3e671_law lin3e675_zero lin3e690_price lin3e695_drop lin3e695_law lin3e695_line lin3e695_low lin3e696_law lin3e699_guard lin3e714_train lin3e716_iter lin3e716_rear lin3e717_paid lin3e718_object lin3e722_price lin3e725_tag lin3e726_cap lin3e726_lean lin3e726_paid lin3e728_guard lin3e729_caller lin3e729_slots lin3e734_room lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3e93_sweep lin3e9_unit lin3f10_guard lin3f17_item lin3f17_row lin3f20_seed lin3f26_base lin3f27_fold lin3f27_link lin3f40_pay lin3f54_fee lin3f56_shape lin3f71_body lin3f79_base lin3f80_f26_generic lin3i22_rear lin3i43_slots lin3i49_form lin3r_rules lin3v04_band lin3v05_band lin3v06_coarse lin3v19_floor lin3v19_hbot lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3w14_loose lin3w14_rewind lin3w14_stop lin3w24_slot lin3x04_site lin3x04_step.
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
(* lin3xt0_kvis (stage lin3xt0): THE VISIT OF A TALL ROW IN THE CHILD'S REGISTER (lin3f17_row.rowAt / lin3f27_link.frontAt, StepOKL), any row (d,r,u,m): no row index, no level, no checker.
   row_last_f: the lowest visit from either head (lin3w24_tight.row_last had head 0 only), so ONE visit (m=u+1) is enough;  rewind_f: any number >= 1 of visits;  walk_tall: gaps, visits and returned slot = rowRuns, with q <= q'. *)
Local Notation F1 := lin3f27_link.F1.
Section Last.
Variables (d:ldat) (r:Z) (u0:nat).
Hypothesis Hreg:128<=dP d.
Hypothesis Hlined:linedUp d.
Hypothesis Hpaid:paidOK d r u0.
Hypothesis Hmid:midOK d r u0.
Hypothesis Hend:leanOK d r u0.
Theorem row_last_f mg (f:bool) u m q s :
 let h:=wideMarker d r u in let P:=dP d in let y:=q+P+3+(m-h)+(if f then 1 else 0) in
 (1<=mg)%Z -> u0<=u -> 0<h -> canKeep d r u m -> pricesFit d r u m ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 lin3f17_row.rowAt mg P f q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  (frontAt mg P FE y e \/ frontAt mg P FV (S y) e) /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros h P y R U H Keep G Q V A. unfold y. clear y.
 destruct f.
 2:{ rewrite Nat.add_0_r. exact (lin3w24_tight.row_last d r u0 Hreg Hlined Hpaid Hmid Hend mg u m q s R U H Keep G Q V A). }
 pose proof Keep as (_ & Fit & F & X & _). unfold lin3e675_zero.fitsRow in Fit. cbv zeta in Fit. fold h in Fit.
 destruct (Z_le_gt_dec (tollL P) (valueAt d r u h)) as [Pay|Lean].
 - assert (Cost:Z.leb (tollL (dP d)) (valueAt d r u h)=true) by (apply Z.leb_le;exact Pay).
   destruct (Nat.lt_ge_cases h m) as [Lt|Ge].
   + destruct (lin3f80_f26_generic.row_paid_c d r u0 Hreg Hpaid mg true u m q s R U H Lt G Q V Pay A) as (obj & len & e & Run & M & I).
     exists obj,len,e. split;[exact Run|]. split;[left;exact M|]. intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
   + assert (Em:h=m) by (destruct Fit as [J|[J _]];lia).
     pose proof (Hpaid u (q+P+1) U H ltac:(fold P;lia) Pay) as E.
     destruct (lin3f17_item.paid_train mg _ _ R (lin3f17_row.rowK_ok true) P q s Hreg Q ltac:(lia) A) as (a & Tr & Va).
     destruct (lin3f20_seed.unit_alone mg P true s a _ _ (q+P+1) R Hreg ltac:(lia) ltac:(lia) E Tr Va) as (v & O & M).
     do 2 eexists. exists v. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|].
     split;[left|].
     * replace (q+P+3+(m-h)+1) with (3+(q+P+1)) by lia. exact M.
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
     destruct (lin3f17_item.lean_train mg _ _ R (lin3f17_row.rowK_ok true) P p q s t Hreg Fp Q ltac:(lia) A Z4 Z1 Gm) as (a & Tr & Va).
     fold j in Tr.
     destruct (lin3f20_seed.unit_alone mg P true s a _ _ (q+P+2) R Hreg ltac:(lia) ltac:(lia) Out Tr Va) as (v & O & M).
     do 2 eexists. exists v. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|].
     split;[left|].
     * replace (q+P+3+(m-h)+1) with (3+(q+P+2)) by lia. exact M.
     * intro B. unfold putRear. fold h x. rewrite Cost. fold p.
       unfold remainderAt. rewrite (proj1 (length_zero_iff_nil _) ltac:(rewrite Len;lia)).
       match type of Out with endBounds _ _ ?g =>
         change (leanRear d r u h p (trailRuns [] B)) with
           (trailRuns (sixGap P::leanGs p j t) (runsA p (Some g) (trailRuns [] B))) end.
       rewrite (view_unit (sixGap P::leanGs p j t) p _ (trailRuns [] B) ltac:(lia)). reflexivity.
   + set (gs:=skipn (S h) (passGaps d r u m)) in *.
     destruct (lin3f80_f26_generic.row_lean_c d r u0 Hreg Hmid Hend mg true u q s (fall d (valueAt d r u h)) gs R U ltac:(lia) T Q
       ltac:(fold h P;lia) (conj F Cost2) D A) as (obj & len & e & Run & M & I).
     exists obj,len,e. split;[exact Run|]. split.
     * left. replace (q+P+3+(m-h)+1) with (q+P+4+length gs+1) by (rewrite Len;lia). exact M.
     * intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
Qed.
Theorem rewind_f mg u m a (f:bool) w s :
 let P:=dP d in
 (1<=mg)%Z -> u0<=u -> lin3w24_tight.layersOK d r u m a ->
 64<=w -> w+S a*(P+3)+m+1+(if f then 1 else 0)<=limit P ->
 lin3f17_row.rowAt mg P f w 3 s ->
 exists obj len e y,lin3f79_base.StepOKL s obj len e /\
  (frontAt mg P FE y e \/ frontAt mg P FV (S y) e) /\
  y+savedCount d r u m (S a)=w+S a*(P+3)+m+(if f then 1 else 0) /\ savedCount d r u m (S a)<=m /\
  forall B,den (rearAfter d r u m (S a) B) 0inf=obj (den B 0inf).
Proof.
 intros P R U (H & Hm & Keep & Fit & Sw) Q L A. set (h:=wideMarker d r u) in *.
 assert (Sv:savedCount d r (S u) h a<=h) by (eapply lin3w24_tight.guards_saved;eassumption). pose proof (lin3w14_rewind.saved_shift d r u m a) as SE. fold h in SE. rewrite <-SE in Sv.
 rewrite Nat.mul_succ_l in L.
 destruct (lin3f80_f26_generic.row_rewind_c d r u0 Hreg Hlined Hpaid Hmid Hend mg (S u) h a R ltac:(lia) Sw f w s Q
   ltac:(fold P;lia) A) as (o1 & l1 & e1 & y1 & Run1 & Rw & Y & I1). fold P in Rw,Y.
 rewrite <-SE in Y.
 set (f1:=match a with 0=>f | S _=>false end) in *.
 assert (Fe:(match a with 0=>0 | S _=>if f then 1 else 0 end)+(if f1 then 1 else 0)=if f then 1 else 0) by (unfold f1;destruct a,f;reflexivity).
 destruct (row_last_f mg f1 u m y1 e1 R U H Keep Fit ltac:(lia) ltac:(fold h P;lia) Rw) as (o2 & l2 & e2 & Run2 & End & I2).
 fold h P in End.
 exists (fun x=>o1 (o2 x)),(l1+l2),e2,(y1+P+3+(m-h)+(if f1 then 1 else 0)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split;[rewrite Nat.mul_succ_l;lia|]. split;[lia|].
 intro B. rewrite lin3w14_rewind.rear_shift. fold h. rewrite I1,I2. reflexivity.
Qed.
End Last.
(* the layers of a tall row: hypotheses of lin3xt0_visit *)
Theorem tall_layersOK (d:ldat) (r:Z) (i u m:nat) :
 lin3e725_tag.plainRow d r -> dlam d=lin3e39_inst.lamT i -> lin3e318_three.rapid d -> linedUp d -> lin3e695_turn.markedFrom d r u ->
 (tollL (dP d)<=rowPrice d r u)%Z -> pricesFit d r u (u/2) -> 2<=u -> u<m -> (valueAt d r (m-1) 0<=AP (dP d))%Z ->
 lin3w24_tight.layersOK d r u (u/2) (m-u-1).
Proof.
 intros Pl Li Ra Lu Mk Tl Pf U2 UM Pos.
 assert (Pk:forall v,u<=v -> v<m -> 0<wideMarker d r v) by (intros v; eapply lin3xt0_visit.Pk;eassumption).
 assert (Kc:forall t,canKeep d r (u+t) (savedCount d r u (u/2) t)) by (intro t;eapply lin3xt0_visit.Kc;eassumption).
 pose proof (proj1 (lin3e664_prefix.usable d r u (proj1 Pl))) as Le. cbv zeta in Le.
 unfold lin3w24_tight.layersOK. pose proof (Kc 0) as K0. cbn [savedCount] in K0. rewrite Nat.add_0_r in K0.
 split;[exact (Pk u (le_n _) UM)|]. split;[exact Le|]. split;[exact K0|]. split;[exact Pf|].
 intros a J. cbv zeta. rewrite <-(lin3w14_rewind.saved_shift d r u (u/2) a). replace (S u+a) with (u+S a) by lia.
 pose proof (Pk (u+S a) ltac:(lia) ltac:(lia)) as Z.
 destruct (proj1 Pl) as (D & _ & C & _).
 pose proof (Kc a) as (_ & _ & Fa & _). destruct (lin3e663_drift.next_bar d r (u+a) i D C Li Fa) as [_ B].
 pose proof (lin3xe5_cut.retreat_two i) as R2. replace (S (u+a)) with (u+S a) in B by lia.
 split;[exact Z|]. split;[cbn [savedCount];lia|]. split;[exact (Kc (S a))|].
 cbn [savedCount]. pose proof (lin3e725_tag.emitted_tags d r (u+a) Pl) as E. replace (S (u+a)) with (u+S a) in E by lia. exact E.
Qed.
(* the returned slot of ANY generated row with u >= 9 *)
Theorem slot_basic d r u m : lin3f59_rows.basicRow (d,r,u,m,returnFields d r u) -> 9<=u -> lin3w24_slot.slotOK (dP d) (returnFields d r u).
Proof.
 intros (_ & R & A & M & _ & Fund) U9.
 pose proof (proj1 (proj2 A)) as D. pose proof (proj1 (proj2 (proj1 (proj1 A)))) as Lm.
 pose proof (Nat.div_mod u 4 ltac:(lia)) as Dv. pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as Mb.
 pose proof (Nat.div_mod (u-9) 4 ltac:(lia)) as Dw. pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)) as Mw.
 assert (Pay:forall i,1<=i<u -> earlyPrice (dP d) (rowPrice d r i)).
 { intros i I. destruct (lin3e570_block.price_bounds _ _ _ (Fund i ltac:(lia))) as [L0 U0].
   split;[exact L0|]. split;[lia|]. exact (lin3e725_tag.plain_digit d r i (i/2) A ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia)). }
 assert (Cs:u mod 4=0 \/ u mod 4=1 \/ u mod 4=2 \/ u mod 4=3) by lia.
 destruct Cs as [E|[E|[E|E]]].
 - right. exact (lin3w07_rows.pair_slot_returned d r u R A M U9 E Fund).
 - left. assert (Y:u=thirdDate (thirdLength u)) by (unfold thirdLength,thirdDate in *;lia).
   exact (lin3f56_shape.bot_none d r u _ R D Lm Y (fun i I=>Pay i ltac:(unfold localDate in I;lia))).
 - left. assert (Y:u=S (thirdDate (thirdLength u))) by (unfold thirdLength,thirdDate in *;lia).
   destruct (lin3f54_fee.phase_one_guard d r u FE R D Lm Y) as [G _]; [intros i I;apply Pay;clear -I Y;unfold localDate,thirdDate in *;lia|]. exact (G ltac:(discriminate)).
 - left. assert (Y:u=S (S (thirdDate (thirdLength u)))) by (unfold thirdLength,thirdDate in *;lia).
   exact (lin3f56_shape.bot_word d r u R D Lm Y (fun i I=>Pay i ltac:(unfold localDate in I;lia))).
Qed.
(* THE WALK *)
Local Transparent lin3f27_link.rowGrow lin3f27_link.rowRuns lin3e766_roll.afterPasses savedCount rearAfter.
Theorem walk_tall mg d r u m v fr lo hi q s : let P:=dP d in
 rOK mg -> rOK (mg+2) -> 128<=P -> linedUp d -> paidOK d r u -> midOK d r u -> leanOK d r u -> u<m ->
 lin3w24_tight.layersOK d r u (u/2) (m-u-1) -> 0<savedCount d r u (u/2) (m-u) -> pricesFit d r m (savedCount d r u (u/2) (m-u)) -> lin3w24_slot.slotOK P v ->
 64<=lo -> Pnx P+37<=lo -> hi+lin3f27_link.rowGrow d r u m+3<=limit P -> lo<=q<=hi -> frontAt mg P fr q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\ frontAt (mg+botMg v) (Pnx P) (botFront FE v) q' e /\ q<=q'<=q+lin3f27_link.rowGrow d r u m /\
  forall T,den (lin3f27_link.rowRuns d r u m v T) 0inf=obj (den T 0inf).
Proof.
 intros P R0 R2 L Ln Hp Hm He Um Ly Cp [Len Tg] Sl Lo Mid Hi Q H. unfold lin3f27_link.rowGrow,lin3f27_link.rowRuns,lin3e766_roll.afterPasses in *. fold P in Hi|-*.
 remember (m-u-1) as a eqn:Ea0. assert (Ea:m-u=S a) by lia. rewrite Ea in Cp,Len,Tg,Hi|-*. set (c:=savedCount d r u (u/2) (S a)) in *.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct (gaps_front mg P fr _ q s R1 L Tg ltac:(lia) ltac:(rewrite Len;lia) H) as (e1 & E1 & M1).
 rewrite Len in M1. pose proof (gapAdj_le fr c) as Adj.
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 set (f:=match fr with F1=>true | _=>false end).
 assert (M1':lin3f17_row.rowAt mg P f (q+c-gapAdj fr c) 3 e1).
 { unfold f. destruct c as [|c0];[lia|]. unfold frontAt in M1. destruct fr;exact M1. }
 assert (Cu:c<=u/2).
 { pose proof Ly as Ly2. unfold lin3w24_tight.layersOK in Ly2. cbv zeta in Ly2. destruct Ly2 as (_ & Hh & _ & _ & Sw). assert (Sv:savedCount d r (S u) (wideMarker d r u) a<=wideMarker d r u) by (eapply lin3w24_tight.guards_saved;[exact L|exact Sw]). unfold c. rewrite lin3w14_rewind.saved_shift. lia. }
 destruct (rewind_f d r u L Ln Hp Hm He mg u (u/2) a f (q+c-gapAdj fr c) e1 R1 (le_n u) Ly ltac:(lia) ltac:(fold P;destruct f;lia) M1')
   as (o2 & l2 & e2 & y & Run2 & End & Sz & _ & D2). fold P in End,Sz. fold c in Sz.
 assert (Yr:q+S a*(P+3)<=y+1 /\ q<=y /\ y<=q+S a*(P+3)+u/2+1) by (rewrite Nat.mul_succ_l in *;destruct f;lia).
 assert (B:exists o l e q',lin3f79_base.StepOKL e2 o l e /\ frontAt (mg+botMg v) (Pnx P) (botFront FE v) q' e /\ y<=q'<=y+3*P+9 /\
   forall T,den (slotRuns P v T) 0inf=o (den T 0inf)).
 { destruct End as [M|M].
   - exact (lin3w24_slot.slot_from_E mg P v y e2 R0 R2 L Sl ltac:(lia) ltac:(lia) M).
   - exact (lin3w24_slot.slot_from_V mg P v y e2 R0 R2 L Sl ltac:(lia) ltac:(lia) M). }
 destruct B as (o & l & e & q' & Run & M & W & D).
 do 3 eexists. exists q'.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run))|].
 split;[exact M|]. split;[lia|].
 intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers,D2,D. reflexivity.
Qed.

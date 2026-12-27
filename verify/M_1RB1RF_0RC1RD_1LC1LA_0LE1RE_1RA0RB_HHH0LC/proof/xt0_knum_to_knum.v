(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e103_to_xv8_ftr e105_to_e707_train e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper
 e202_to_i05_turn e20_to_ex5_tie e239_to_e506_start e259_to_i38_budget e30_to_e40_chk e318_to_e675_turn e331_pack_to_pack e343_to_e695_law
 e38_to_e579_speed e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e477_to_f03_head
 e491_to_e706_join e547_to_h17_limit e565_to_exv_law e585_to_e684_depth e586_to_e762_edge e648_to_x93_return e650_to_xv4_visit e652_to_i37_row
 e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e697_to_h22_four e708_to_x04_series e714_to_x04_gap e715_to_v19_ctwo e725_space_to_space
 e734_to_i48_rear e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e774_to_xf2_cut
 e786_to_v10_fold e83_to_e89_tokj ex1_to_ya1_cond ex4_to_xf1_pass exv_to_exv_rows f02_to_zq_fold f17_to_h93_rows f29_to_v23_size f55_to_w32_cstop
 f56_to_xe5_cut h68_to_x12_v_i40_rows i04_to_v06_grow i12_to_w12_guards i24_to_x05_three i47_to_v14_pinchs v04_band_to_bsite v14_to_v15_turn
 v18_to_w43_level v18_to_xf4_cut v19_to_w37_seed w12_to_w14_rootg w14_to_w14_head w14_to_x04_exits w14_to_xf5_mark w14_to_y03_kid w24_to_xs9_two
 w27_to_xt0_tall w41_to_xt7_root xe2_to_xs4_rows.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xt0_kvis.
(* The visit of a tall row in the child's register (lin3f17_row.rowAt / lin3f27_link.frontAt, StepOKL), any row (d,r,u,m): no row index, no level, no checker.
   row_last_f: the lowest visit from either head (lin3w24_tight.row_last had head 0 only), so one visit (m=u+1) is enough;  rewind_f: any number >= 1 of visits;  walk_tall: gaps, visits and returned slot = rowRuns, with q <= q'. *)
Import lin3e108_l1 lin3e573_order lin3e594_prefix lin3e548_cut lin3e664_head lin3e695_low lin3e717_paid lin3e566_core lin3e565_seed lin3e722_price
 lin3e734_room lin3e718_object lin3f17_item lin3e41_tow lin3e42_fast lin3e221_loop lin3r_rules lin3b2_rle lin3e9_unit lin3e227_upper lin3e525_tick
 lin3e671_law lin3e223_place lin3e35_kap lin3e699_guard lin3f10_guard lin3e714_train lin3e696_law lin3e716_rear lin3f20_seed lin3e38_lvl lin3e437_six
 lin3e554_source lin3e668_law lin3f17_row lin3e728_guard lin3f26_base lin3e729_slots lin3e93_sweep lin3e20_zone lin3e756_wide lin3e786_switch
 lin3e786_test lin3e695_law lin3e787_stop lin3f56_shape lin3e570_row lin3e695_drop lin3e659_bound lin3e729_caller lin3e716_iter lin3e675_zero
 lin3e40_w4 lin3e663_drift lin3e663_rate lin3f27_fold lin3e653_start lin3e565_tail lin3f71_body lin3e725_tag lin3f40_pay lin3f27_link lin3f54_fee
 lin3e695_line lin3e726_lean lin3e726_paid lin3v19_hbot.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow
 wideMarker valueAt rowPrice tollL rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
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
       unfold paidRear. fold P. rewrite (view_unit [sixGap P] P _ (trailRuns [] B) ltac:(clear - Ge Hreg P h;lia)). reflexivity.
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
     assert (Z4:(4<=Z.of_N (t-2)%N)%Z) by (unfold t;(clear - E Em Fp P h p t x;lia)).
     destruct (lin3f17_item.lean_train mg _ _ R (lin3f17_row.rowK_ok true) P p q s t Hreg Fp Q ltac:(clear - Em Fp P V Z4 h p t x;lia) A Z4 Z1 Gm) as (a & Tr & Va).
     fold j in Tr.
     destruct (lin3f20_seed.unit_alone mg P true s a _ _ (q+P+2) R Hreg ltac:(clear - Em Fp Hreg P Q Z4 h p t;lia) ltac:(clear - Em Fp P V Z4 h p t x;lia) Out Tr Va) as (v & O & M).
     do 2 eexists. exists v. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|].
     split;[left|].
     * replace (q+P+3+(m-h)+1) with (3+(q+P+2)) by (clear - Em Fp P Z4 h p t x;lia). exact M.
     * intro B. unfold putRear. fold h x. rewrite Cost. fold p.
       unfold remainderAt. rewrite (proj1 (length_zero_iff_nil _) ltac:(rewrite Len;(clear - Em Fp P Z4 h p t x;lia))).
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
(* The layers of a tall row. *)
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
(* the returned slot of any row with u >= 9 *)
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
(* The walk *)
Local Transparent lin3f27_link.rowGrow lin3f27_link.rowRuns lin3e766_roll.afterPasses savedCount rearAfter.
Theorem walk_tall mg d r u m v fr lo hi q s : let P:=dP d in
 rOK mg -> rOK (mg+2) -> 128<=P -> linedUp d -> paidOK d r u -> midOK d r u -> leanOK d r u -> u<m ->
 lin3w24_tight.layersOK d r u (u/2) (m-u-1) -> 0<savedCount d r u (u/2) (m-u) -> pricesFit d r m (savedCount d r u (u/2) (m-u)) -> lin3w24_slot.slotOK P v ->
 64<=lo -> Z.to_nat (mg-536870912)+(Pnx P+37)<=lo -> hi+lin3f27_link.rowGrow d r u m+3<=limit P -> lo<=q<=hi -> frontAt mg P fr q s ->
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
 destruct (rewind_f d r u L Ln Hp Hm He mg u (u/2) a f (q+c-gapAdj fr c) e1 R1 (le_n u) Ly ltac:(clear - Adj Cp Lo Q Um c;lia) ltac:(fold P;destruct f;(clear - Cp Hi L P Q Um c;lia)) M1')
   as (o2 & l2 & e2 & y & Run2 & End & Sz & _ & D2). fold P in End,Sz. fold c in Sz.
 assert (Yr:q+S a*(P+3)<=y+1 /\ q<=y /\ y<=q+S a*(P+3)+u/2+1) by (rewrite Nat.mul_succ_l in *;destruct f;(clear - Adj Cp Cu Ea0 L Lo P Q Sz Um c;lia)).
 assert (B:exists o l e q',lin3f79_base.StepOKL e2 o l e /\ frontAt (mg+botMg v) (Pnx P) (botFront FE v) q' e /\ y<=q'<=y+3*P+9 /\
   forall T,den (slotRuns P v T) 0inf=o (den T 0inf)).
 { destruct End as [M|M].
   - exact (lin3w24_slot.slot_from_E mg P v y e2 R0 R2 L Sl ltac:(clear - Adj Cp Cu Ea0 L Lo Mid P Q Sz Um Yr c f;lia) ltac:(clear - Adj Cp Hi Lo P Q Um Yr c;lia) M).
   - exact (lin3w24_slot.slot_from_V mg P v y e2 R0 R2 L Sl ltac:(clear - Adj Cp Cu Ea0 L Lo Mid P Q Sz Um Yr c f;lia) ltac:(clear - Adj Cp Hi Lo P Q Um Yr c;lia) M). }
 destruct B as (o & l & e & q' & Run & M & W & D).
 do 3 eexists. exists q'.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run))|].
 split;[exact M|]. split;[lia|].
 intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers,D2,D. reflexivity.
Qed.
End lin3xt0_kvis.

Module lin3xt0_krow.
(* The child's row list with tall rows anywhere.  kidRow: a row is a met deadline (m=u) or a cut row whose toll is paid at the half marker (kidFacts); a cut row of the old kind is a special case (its toll at u/2 is one of its facts).
   rows_link5: any list of such rows, any entry front, by induction (the row index is only the constant i of the descriptor, i<=k). *)
Import lin3e565_seed lin3e570_block lin3e722_price lin3e41_tow lin3e42_fast lin3e221_loop lin3r_rules lin3e671_law lin3e223_place lin3e35_kap
 lin3e699_guard lin3f01_site lin3f10_guard lin3e714_train lin3e707_token lin3e696_law lin3e38_lvl lin3e437_six lin3e554_source lin3e668_law
 lin3e20_zone lin3e756_wide lin3e584_row lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f03_guard lin3e705_end
 lin3f18_sweep lin3f56_shape lin3e570_row lin3e659_bound lin3e729_caller lin3f56_rear lin3f56_lean lin3e716_iter lin3e318_three lin3e566_law
 lin3e41_fin lin3e768_choose lin3f58_third lin3f59_rows lin3e684_depth lin3f34_rows lin3f57_rear lin3f27_fold lin3e653_start lin3e565_tail
 lin3e640_stop lin3e762_edge lin3e735_train lin3e735_read lin3e725_tag lin3f02_site lin3f34_entry lin3f50_ten lin3f55_class lin3f63_eight
 lin3f68_rooms lin3f27_link lin3f49_tail lin3i30_top lin3v19_hbot lin3v22_rows lin3w07_rows.
Local Notation FE := lin3f27_link.FE.
Local Notation rowsLink4 := lin3v23_rowt.rowsLink4.
Local Notation rowFront4 := lin3v23_rowt.rowFront4.
Local Notation rowsFront4 := lin3v23_rowt.rowsFront4.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow
 wideMarker lin3e573_order.valueAt rowPrice lin3e227_upper.tollL rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt
 lin3e653_site.fourthAge.
Definition kidFacts (k i:nat) (d:ldat) (r:Z) (u m:nat) : Prop :=
 dlam d=lin3e39_inst.lamT i /\ dkap d=lin3e39_inst.kapT k i /\ dP d=PL k (S i) /\ rapid d /\ lin3e695_turn.markedFrom d r u /\ 2*(8*k+64+8*i)<=u /\ u<m /\
 (tollL (dP d)<=rowPrice d r u)%Z /\ (valueAt d r (m-1) 0<=lin3e9_unit.AP (dP d))%Z.
Theorem tall_link4_lean k i mg d r u m fr lo hi : let P:=dP d in let v:=returnFields d r u in
 7<=k -> i<=k -> lin3f59_rows.basicRow (d,r,u,m,v) -> dlam d=lin3e39_inst.lamT i -> dP d=lin3e38_lvl.PL k (S i) -> lin3e318_three.rapid d -> lin3e695_turn.markedFrom d r u -> 9<=u ->
 (lin3f56_lean.clearOK d r u /\ lin3f27_link.paidOK d r u /\ lin3f27_link.midOK d r u /\ lin3f27_link.leanOK d r u) -> u<m -> (tollL (dP d)<=rowPrice d r u)%Z -> (valueAt d r (m-1) 0<=lin3e9_unit.AP (dP d))%Z -> rOK mg -> rOK (mg+2) ->
 64<=lo -> Z.to_nat (mg-536870912)+(Pnx P+37)<=lo -> hi+rowGrow d r u m+3<=limit P -> rowsLink4 mg P fr lo hi [(d,r,u,m,v)] (rowFront4 d r u m v fr).
Proof.
 intros P v K I B El Ep Ra Mk Ub Lean Um Tl Zr R0 R2 L64 Lo Hi. pose proof B as (_ & R & Pl & M & Lu & Fund).
 destruct Lean as (_ & HA & HB & HC).
 assert (P128:128<=dP d) by (pose proof (proj1 (proj1 R));lia).
 pose proof (lin3i17_zone.cut_gaps d r u m _ B ltac:(lia)) as Pf.
 pose proof (lin3xt0_kvis.tall_layersOK d r i u m Pl El Ra Lu Mk Tl Pf ltac:(lia) Um Zr) as Ly.
 assert (U2:2<=u) by lia.
 assert (Cp:0<savedCount d r u (u/2) (m-u)) by (eapply lin3xt0_visit.positive_tall;eassumption).
 assert (La:lin3e725_tag.pricesFit d r m (savedCount d r u (u/2) (m-u))) by (eapply lin3xt0_visit.last_tall;eassumption).
 pose proof (lin3xt0_kvis.slot_basic d r u m B ltac:(lia)) as Sl.
 split.
 { intros _. cbn [rowsMg]. pose proof (botMg_bound v). unfold rOK in *. lia. }
 intros q s Q H.
 destruct (lin3xt0_kvis.walk_tall mg d r u m v fr lo hi q s R0 R2 P128 Lu HA HB HC Um Ly Cp La Sl L64 Lo Hi Q H) as (o & l & e & q' & Run & Mg & W & D).
 exists o,l,e,q'. cbn [rowsMg length liftP rowsGrow rowsRuns].
 split;[exact Run|]. split;[|split;[lia|exact D]].
 replace (rowFront4 d r u m v fr) with (botFront FE v); [exact Mg|].
 unfold lin3v23_rowt.rowFront4,midFront. replace (m-u) with (S (m-u-1)) by lia. destruct v as [[[x y] [a|]] [b|]];reflexivity.
Qed.
Theorem tall_link4 k i mg d r u m fr lo hi : let P:=dP d in let v:=returnFields d r u in
 7<=k -> i<=k -> lin3f59_rows.basicRow (d,r,u,m,v) -> kidFacts k i d r u m -> rOK mg -> rOK (mg+2) ->
 64<=lo -> Z.to_nat (mg-536870912)+(Pnx P+37)<=lo -> hi+rowGrow d r u m+3<=limit P -> rowsLink4 mg P fr lo hi [(d,r,u,m,v)] (rowFront4 d r u m v fr).
Proof.
 intros P v K I B (El & Ek & Ep & Ra & Mk & Ub & Um & Tl & Zr).
 exact (tall_link4_lean k i mg d r u m fr lo hi K I B El Ep Ra Mk ltac:(lia) (lin3i43_lean.lean_any d r k i u (PeanoNat.Nat.lt_le_incl _ _ K) I Ep El Ek (proj1 (proj2 (proj2 B))) Ra Ub) Um Tl Zr).
Qed.
Lemma link4_cons mg d r u m v fr f1 fo lo hi ws : rowsLink4 mg (dP d) fr lo hi [(d,r,u,m,v)] f1 ->
 rowsLink4 (mg+botMg v)%Z (Pnx (dP d)) f1 lo (hi+rowGrow d r u m) ws fo -> rowsLink4 mg (dP d) fr lo hi ((d,r,u,m,v)::ws) fo.
Proof.
 intros (G1 & A) (G2 & B). split;[intro R;cbn [rowsMg];exact (G2 (G1 R))|]. intros q s Q H.
 destruct (A q s Q H) as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & D1). cbn [rowsMg length liftP rowsGrow rowsRuns] in M1,W1,D1.
 destruct (B q1 e1 ltac:(lia) M1) as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & D2).
 exists (fun x:side=>o1 (o2 x)),(l1+l2),e2,q2. cbn [rowsMg length liftP rowsGrow rowsRuns].
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M2|]. split;[lia|]. intro T. rewrite D1,D2. reflexivity.
Qed.
Definition kidRow (k:nat) (w:rowD) : Prop := let '(d,r,u,m,v):=w in 9<=u /\ (m=u \/ exists i,i<=k /\ kidFacts k i d r u m).
Theorem rows_link5 k ws : 7<=k -> forall (mg:Z) P fr lo hi,
 (1<=mg)%Z -> (mg+2*Z.of_nat (length ws)+2<=mg+2*Z.of_nat (length ws)+2)%Z ->
 64<=lo -> Z.to_nat (mg+2*Z.of_nat (length ws)-536870912)+(liftP (length ws) P+37)<=lo -> hi+rowsGrow ws+3<=limit P ->
 rowsScale P ws -> List.Forall lin3f59_rows.basicRow ws -> List.Forall (kidRow k) ws -> rowsLink4 mg P fr lo hi ws (rowsFront4 fr ws).
Proof.
 intro K. induction ws as [|[[[[d r] u] m] v] ws IH];intros mg P fr lo hi M1 M2 L64 Fl Ce Sc Bs Dc.
 - exact (lin3v23_rowt.rows_link_of4 [] mg P fr lo hi I).
 - inversion Bs as [|? ? B1 B2];subst. inversion Dc as [|? ? D1 D2];subst.
   cbn [lin3v23_rowt.rowsFront4 rowsScale length rowsGrow liftP] in *. destruct Sc as [EP Sc]. subst P.
   pose proof (botMg_bound v) as B. pose proof (le_liftP (length ws) (Pnx (dP d))) as LL.
   assert (R0:rOK mg) by (unfold rOK;lia). assert (R2:rOK (mg+2)) by (unfold rOK;lia).
   refine (link4_cons mg d r u m v fr (rowFront4 d r u m v fr) _ lo hi ws _ _).
   + destruct D1 as (U9 & [Em|(i & Ik & Fa)]).
     * subst m. refine (lin3v23_rowt.rows_link_of4 [(d,r,u,u,v)] mg (dP d) fr lo hi _).
       apply lin3v23_rows.rows_dec4;[lia|cbn [length];lia|exact L64|cbn [length liftP];clear -Fl LL;lia|cbn [rowsGrow];clear -Ce;lia|exact (conj eq_refl I)|exact (List.Forall_cons _ B1 (List.Forall_nil _))|].
       cbn [lin3v23_rows.rowsDec4]. exact (conj (lin3w14_dec.tie_dec4 d r u v fr U9) I).
     * pose proof B1 as (V & _). subst v.
       exact (tall_link4 k i mg d r u m fr lo hi K Ik B1 Fa R0 R2 L64 ltac:(clear -Fl LL;lia) ltac:(clear -Ce;lia)).
   + apply IH;[lia|lia|exact L64|clear -Fl B;lia| |exact Sc|exact B2|exact D2].
     pose proof (lin3f27_link.limit_mono (dP d) (Pnx (dP d)) ltac:(unfold Pnx;lia)) as LM. clear -Ce LM. lia.
Qed.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
End lin3xt0_krow.

Module lin3xt0_knum.
(* The child's rows from row three up as a list computed from numbers: rowR k a is the row with index a. *)
Import Individual62 lin3e83_law lin3e223_place lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3f10_guard
 lin3f27_link lin3e41_fin lin3e653_start lin3e565_tail lin3e566_law lin3e570_row lin3w11_rows lin3w11_tests lin3w12_level lin3w48_fast lin3xe2_rows.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker horizonX horizonY lin3e93_sweep.p4 lin3e111_marg.BQ rowPrice tollL rowFund
 lin3e729_caller.returnFields lin3e653_find.limitAt safeT zeroT highT.
Definition rowR k a : lin3f27_fold.rowD := lin3f34_rows.rowOf (profile k a) (amount k a) (ud k a) (md k a).
(* The rear of the entry is row three followed by the rows above it. *)

Lemma rear_list k z : 7<=k -> k=z+7 -> lin3e768_choose.extra k=false -> lin3f34_entry.rearRows k z=lin3f34_rows.thirdRow k::List.map (rowR k) (List.seq 0 (S z)).
Proof.
 intros K Kz Ex. unfold lin3f34_entry.rearRows. cbv zeta. rewrite Ex.
 cbn [List.seq List.map]. rewrite <-List.seq_shift,List.map_map. reflexivity.
Qed.
End lin3xt0_knum.

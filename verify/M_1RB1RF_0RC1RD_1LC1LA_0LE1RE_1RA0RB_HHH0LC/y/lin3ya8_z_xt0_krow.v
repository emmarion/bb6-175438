(* lin3ya8_z_xt0_krow: lin3xt0_krow over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e111_marg lin3e137_cnt lin3e227_upper lin3e27_geo lin3e653_find lin3e653_site lin3e699_pin lin3e712_rest lin3e786_fields lin3e93_sweep lin3f01_enter lin3f01_trail lin3v05_band.
From L3 Require lin3xt0_visit lin3xt0_kvis lin3ya8_z_xt0_kvis lin3v23_rows lin3xs6_z_v23_rows lin3w48_c_w14_dec lin3i43_lean lin3i17_zone lin3xs6_z_v23_chain lin3v23_rowt lin3xs6_z_v23_rowt lin3e573_order.
From L3 Require lin3e223_place lin3e584_row lin3e668_law lin3e671_law lin3e684_depth lin3e725_tag lin3f27_link lin3f58_third lin3f59_rows lin3f63_eight lin3f79_base lin3v22_cap lin3xs6_z_v23_chain lin3v23_rowt lin3xs6_z_v23_rowt lin3z07_rows22.
From L3 Require Import lin3e785_join lin3e786_test lin3f03_guard lin3e756_wide lin3f02_site.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e223_place lin3e659_bound lin3e671_law lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e318_three lin3e695_law.
From L3 Require Import lin3e695_law lin3e671_law lin3f18_sweep.
From L3 Require Import lin3e668_law lin3e42_fast lin3e722_price lin3e786_switch lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e41_fin lin3e437_six lin3e554_source lin3e42_fast lin3e653_start lin3e565_tail lin3e565_seed lin3e570_row lin3e570_block lin3e714_train lin3xs6_z_e714_train lin3e725_tag lin3e722_price.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e696_law lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard.
From L3 Require Import lin3e705_end lin3f01_site lin3f01_guard lin3f02_site lin3f03_guard lin3f10_guard lin3xs6_z_f10_guard lin3e659_bound lin3e716_iter lin3e714_train lin3xs6_z_e714_train lin3e707_token lin3e696_law lin3e695_law lin3f18_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e725_tag lin3e786_switch lin3e668_law.
From L3 Require Import lin3e729_caller lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
From L3 Require Import lin3e653_start lin3e20_zone lin3e768_choose lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f34_rows lin3f34_entry lin3f35_data lin3f49_tail lin3f50_ten lin3xs6_z_f50_ten lin3e584_row lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f03_guard lin3e684_depth lin3e705_end lin3f18_sweep lin3f55_class lin3f56_rear lin3xs6_z_f56_rear lin3f57_rear lin3xs6_z_f57_rear.
From L3 Require Import lin3f55_class lin3f56_shape lin3xs6_z_f56_shape lin3e570_row lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3f56_rear lin3xs6_z_f56_rear lin3f56_lean lin3e716_iter lin3e318_three lin3e735_train lin3e735_read lin3e725_tag lin3e566_law lin3e41_fin lin3e768_choose lin3f58_third lin3f59_rows lin3e684_depth lin3f34_rows lin3f34_entry lin3f35_data lin3f57_rear lin3xs6_z_f57_rear lin3f27_fold lin3e653_start lin3e565_tail.
From L3 Require Import lin3e640_edge lin3e640_stop lin3e762_edge lin3e735_train lin3e735_read lin3e725_tag lin3f02_site lin3f34_entry lin3f35_data lin3f50_ten lin3xs6_z_f50_ten lin3f55_class lin3f63_eight lin3xs6_z_f63_eight lin3f68_rooms lin3f27_link lin3xs6_z_f27_link lin3f49_tail lin3i30_top lin3xs6_z_i30_top lin3v17_child lin3xs6_z_v17_child lin3v19_hbot lin3xs6_z_v19_hbot lin3v19_hchild lin3v19_hstep lin3xs6_z_v19_hstep lin3v22_rows lin3w07_rows lin3xs6_z_w07_rows.
From L3 Require Import lin3xt0_krow.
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
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice lin3e227_upper.tollL rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation rowsLink4 := lin3xs6_z_v23_rowt.rowsLink4.
Local Notation rowFront4 := lin3v23_rowt.rowFront4.
Local Notation rowsFront4 := lin3v23_rowt.rowsFront4.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation valueAt := lin3e573_order.valueAt.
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
 destruct (lin3ya8_z_xt0_kvis.walk_tall mg d r u m v fr lo hi q s R0 R2 P128 Lu HA HB HC Um Ly Cp La Sl L64 Lo Hi Q H) as (o & l & e & q' & Run & Mg & W & D).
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
 exact (tall_link4_lean k i mg d r u m fr lo hi K I B El Ep Ra Mk ltac:(lia) (lin3i43_lean.lean_any d r k i u K I Ep El Ek (proj1 (proj2 (proj2 B))) Ra Ub) Um Tl Zr).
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
Theorem rows_link5 k ws : 7<=k -> forall (mg:Z) P fr lo hi,
 (1<=mg)%Z -> (mg+2*Z.of_nat (length ws)+2<=mg+2*Z.of_nat (length ws)+2)%Z ->
 64<=lo -> Z.to_nat (mg+2*Z.of_nat (length ws)-536870912)+(liftP (length ws) P+37)<=lo -> hi+rowsGrow ws+3<=limit P ->
 rowsScale P ws -> List.Forall lin3f59_rows.basicRow ws -> List.Forall (kidRow k) ws -> rowsLink4 mg P fr lo hi ws (rowsFront4 fr ws).
Proof.
 intro K. induction ws as [|[[[[d r] u] m] v] ws IH];intros mg P fr lo hi M1 M2 L64 Fl Ce Sc Bs Dc.
 - exact (lin3xs6_z_v23_rowt.rows_link_of4 [] mg P fr lo hi I).
 - inversion Bs as [|? ? B1 B2];subst. inversion Dc as [|? ? D1 D2];subst.
   cbn [lin3v23_rowt.rowsFront4 rowsScale length rowsGrow liftP] in *. destruct Sc as [EP Sc]. subst P.
   pose proof (botMg_bound v) as B. pose proof (le_liftP (length ws) (Pnx (dP d))) as LL.
   assert (R0:rOK mg) by (unfold rOK;lia). assert (R2:rOK (mg+2)) by (unfold rOK;lia).
   refine (link4_cons mg d r u m v fr (rowFront4 d r u m v fr) _ lo hi ws _ _).
   + destruct D1 as (U9 & [Em|(i & Ik & Fa)]).
     * subst m. refine (lin3xs6_z_v23_rowt.rows_link_of4 [(d,r,u,u,v)] mg (dP d) fr lo hi _).
       apply lin3xs6_z_v23_rows.rows_dec4;[lia|cbn [length];lia|exact L64|cbn [length liftP];clear -Fl LL;lia|cbn [rowsGrow];clear -Ce;lia|exact (conj eq_refl I)|exact (List.Forall_cons _ B1 (List.Forall_nil _))|].
       cbn [lin3v23_rows.rowsDec4]. exact (conj (lin3w48_c_w14_dec.tie_dec4 d r u v fr U9) I).
     * pose proof B1 as (V & _). subst v.
       exact (tall_link4 k i mg d r u m fr lo hi K Ik B1 Fa R0 R2 L64 ltac:(clear -Fl LL;lia) ltac:(clear -Ce;lia)).
   + apply IH;[lia|lia|exact L64|clear -Fl B;lia| |exact Sc|exact B2|exact D2].
     pose proof (lin3f27_link.limit_mono (dP d) (Pnx (dP d)) ltac:(unfold Pnx;lia)) as LM. clear -Ce LM. lia.
Qed.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Theorem child_rows5 lowa lowb n z hh cb mg3 fr3 :
 let k:=level n in let q:=lastTurn k in
 let d:=secondD k in let r2:=initialUpper k in let x:=horizonX k in let v:=returnFields d r2 x in
 k=z+7 -> (22<=mg3<=23)%Z -> 2*dP (lin3e584_row.profile k (S z))+64<=lin3xs6_z_v23_chain.low10R lowa lowb n hh cb ->
 (Z.of_nat z<=Z.of_nat z)%Z -> childDec5 n z fr3 ->
 lin3xs6_z_v23_chain.childRowsR lowa lowb n z hh cb mg3 fr3 (rowsFront4 fr3 (rearRows k z)) (lin3v22_cap.yhiOf n z).
Proof.
 intros k q d r2 x v Kz B LF Zc (E & RN & KR & AG).
 fold k in E,RN,KR,AG.
 assert (K:7<=k) by lia.
 pose proof (lin3z07_rows22.rear_limit n z Kz E) as RL. cbv zeta in RL. fold k in RL.
 unfold lin3xs6_z_v23_chain.childRowsR. cbv zeta. fold k.
 assert (E0:k-7-z=0) by lia. rewrite E0,Nat.add_0_r.
 set (lo:=lin3xs6_z_v23_chain.low10R lowa lowb n hh cb) in *.
 set (D:=dP (lin3e584_row.profile k (S z))) in *.
 assert (RR:rearRows k z=thirdRow k::fourthRow k::behindRows k z).
 { unfold rearRows. cbv zeta. rewrite E,E0. unfold shiftRows. rewrite List.app_nil_r. reflexivity. }
 fold k in AG,KR.
 set (hi3:=limit (upperP k)+upperP k+2+finalCall (lin3e671_law.rootDate k)/2+
   S (finalCall (lin3e671_law.rootDate k)-horizonX k)*(Pnx (upperP k)+3)+horizonX k/2+3*Pnx (upperP k)+10) in *.
 fold x in hi3.
 assert (D3:dP (d4K k 0 0 0)=PL k 3) by reflexivity.
 assert (DT:128<=D) by (destruct (origin_basic k z K ltac:(lia)) as (_ & _ & L & _);exact L).
 assert (P3D:Pnx (PL k 3)<=D).
 { unfold D. rewrite lin3e684_depth.price_at. change (Pnx (PL k 3)) with (PL k 4).
   replace (4+S z) with (S z+4) by lia. rewrite <-lin3f63_eight.lift_PL. apply le_liftP. }
 assert (ZD:8*z+8<=D).
 { destruct (lin3v05_band.top_facts k z Kz) as (_ & HTz & _ & _ & Hzz & _). cbv zeta in HTz. fold D in HTz. clear -HTz Hzz. lia. }
 pose proof (lin3f27_link.limit_mono (PL k 3) D ltac:(unfold Pnx in P3D;lia)) as LM3.
 assert (RL2:hi3+rowGrow (d4K k 0 0 0) (thirdValue k 0) (horizonY k) (thirdLength (horizonX k))+
   rowsGrow (fourthRow k::behindRows k z)+3*D+Pnx D+40<=limit (PL k 3)).
 { pose proof RL as RL'. rewrite RR,(lin3f58_third.third_row_eq k K) in RL'. unfold rowOf in RL'.
   change (rowsGrow ((d4K k 0 0 0,thirdValue k 0,horizonY k,thirdLength (horizonX k),
      returnFields (d4K k 0 0 0) (thirdValue k 0) (horizonY k))::fourthRow k::behindRows k z))
    with (rowGrow (d4K k 0 0 0) (thirdValue k 0) (horizonY k) (thirdLength (horizonX k))+
      rowsGrow (fourthRow k::behindRows k z)) in RL'.
   clear -RL'. lia. }
 assert (RO:rowsLink4 mg3 (Pnx (Pnx (upperP k))) fr3 lo hi3 (rearRows k z) (rowsFront4 fr3 (rearRows k z))).
 { assert (LN0:length (rearRows k z)=2+z) by (rewrite RR;cbn [length];unfold behindRows;rewrite List.length_map,List.length_seq;lia).
   apply (rows_link5 k _ K).
   + lia.
   + rewrite LN0. lia.
   + clear -LF. lia.
   + rewrite LN0. change (Pnx (Pnx (upperP k))) with (PL k 3). rewrite lin3f63_eight.lift_PL. replace (2+z+3) with (4+S z) by lia. rewrite <-lin3e684_depth.price_at. fold D. clear -LF ZD B. lia.
   + pose proof RL2 as RL'. rewrite RR,(lin3f58_third.third_row_eq k K). unfold rowOf. unfold fourthRow,rowOf in RL'|-*. cbn [rowsGrow] in RL'|-*. change (Pnx (Pnx (upperP k))) with (PL k 3). clear -RL'. lia.
   + rewrite RR,(lin3f58_third.third_row_eq k K). unfold rowOf,fourthRow. cbn [rowsScale]. split;[reflexivity|]. split;[reflexivity|]. change (Pnx (Pnx (Pnx (Pnx (upperP k))))) with (PL k (5+0)). apply behind_scale.
   + rewrite RR. exact (List.Forall_cons _ (third_basicRow k K) (List.Forall_cons _ (lin3f59_rows.fourth_basic k ltac:(lia)) (lin3f59_rows.behind_basic k z ltac:(lia) ltac:(lia)))).
   + exact KR. }
 split;[exact E|]. split;[exact RN|]. split;[exact RO|].
 split.
 { pose proof (lin3f63_eight.rear_scale n z Kz E) as RS. unfold rearScaleZ in RS. cbv zeta in RS. fold k in RS.
   rewrite E0,Nat.add_0_r in RS. exact RS. }
 pose proof (mg_range (rearRows k z) mg3) as MR.
 assert (LN:length (rearRows k z)=2+z).
 { rewrite RR. cbn [length]. unfold behindRows. rewrite List.length_map,List.length_seq. lia. }
 rewrite LN in MR.
 destruct (origin_basic k z K ltac:(lia)) as (A & M & L & _).
 destruct (both_regular k (S z) ltac:(lia)) as [RA _].
 intros w Ex.
 assert (Ex2:=Ex). unfold tenFull in Ex2. cbv zeta in Ex2. rewrite Nat.add_0_r in Ex2.
 change (lastPhase 0) with 3 in Ex2.
 destruct Ex2 as (s & p & v0 & St & Band & Ten & Exa & LP).
 split.
 - pose proof (ten_form _ _ v0 w Ten Exa) as F.
   assert (Tg:pricesFit (lin3e584_row.profile k (S z)) (originR k z) 10 5).
   { refine (original_prices _ _ 10 A (Nat.lt_0_succ 9) (marker_room _ RA M) _).
     pose proof (LP : lastPrices (lin3e584_row.profile k (S z)) (originR k z) 3) as LP3. destruct LP3 as [_ V]. exact (V 9 ltac:(lia)). }
   destruct Tg as [Len _].
   rewrite F. do 4 eexists. split;[reflexivity|]. rewrite last_length,Len. reflexivity.
 - pose proof (gapAdj_le (rowsFront4 fr3 (rearRows k z)) 5) as [GA _].
   refine (ten_guard0 _ _ _ _ _ _ _ s p v0 w RA A M L (ten_word _ _ RA A M L LP) _ _ _ AG _ _ _ _ St Band Ten Exa LP).
   + unfold rOK. lia.
   + unfold rOK. lia.
   + clear -LF. lia.
   + fold D. clear -LF GA ZD MR B. lia.
   + fold D. clear -RL LM3. lia.
   + fold D. pose proof (lin3f27_link.limit_mono D (Pnx D) ltac:(unfold Pnx;lia)) as LM. clear -RL LM3 LM. lia.
   + unfold lin3v22_cap.yhiOf. cbv zeta. fold k. rewrite E0,Nat.add_0_r. fold D x hi3. clear. lia.
Qed.

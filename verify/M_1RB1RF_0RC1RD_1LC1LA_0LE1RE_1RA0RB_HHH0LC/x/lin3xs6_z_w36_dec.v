(* lin3xs6_z_w36_dec: lin3w36_dec WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w36_dec. *)
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e38_lvl lin3e41_fin lin3e41_tow lin3e437_six lin3e554_source lin3e565_tail lin3e566_law lin3e584_row lin3e640_edge lin3e640_stop lin3e653_start lin3e668_law lin3e671_law lin3e684_depth lin3e699_guard lin3e714_train lin3xs6_z_e714_train lin3e725_tag lin3e729_caller lin3e735_read lin3e735_train lin3e762_edge lin3f10_guard lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f34_entry lin3f34_rows lin3f35_data lin3f49_tail lin3f50_ten lin3xs6_z_f50_ten lin3f55_class lin3f58_third lin3f59_rows lin3f63_eight lin3xs6_z_f63_eight lin3v22_cap lin3v22_rows lin3v23_chain lin3xs6_z_v23_chain lin3v23_rows lin3xs6_z_v23_rows lin3v23_rowt lin3xs6_z_v23_rowt lin3w36_chain lin3xs6_z_w36_chain lin3w36_row lin3xs6_z_w36_row lin3w36_third lin3xs6_z_w36_third lin3z07_rows22.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e38_lvl lin3e41_tow lin3e223_place lin3e671_law lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e671_law.
From L3 Require Import lin3e668_law lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e41_fin lin3e437_six lin3e554_source lin3e653_start lin3e565_tail lin3e714_train lin3xs6_z_e714_train lin3e725_tag.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law lin3e223_place lin3e699_guard.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e725_tag lin3e668_law.
From L3 Require Import lin3e729_caller lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
From L3 Require Import lin3e653_start lin3e20_zone lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f34_rows lin3f34_entry lin3f35_data lin3f49_tail lin3f50_ten lin3xs6_z_f50_ten lin3e584_row lin3e684_depth lin3f55_class.
From L3 Require Import lin3f55_class lin3f27_link lin3xs6_z_f27_link lin3e729_caller lin3e735_train lin3e735_read lin3e725_tag lin3e566_law lin3e41_fin lin3f58_third lin3f59_rows lin3e684_depth lin3f34_rows lin3f34_entry lin3f35_data lin3f27_fold lin3e653_start lin3e565_tail.
From L3 Require Import lin3e640_edge lin3e640_stop lin3e762_edge lin3e735_train lin3e735_read lin3e725_tag lin3f34_entry lin3f35_data lin3f50_ten lin3xs6_z_f50_ten lin3f55_class lin3f63_eight lin3xs6_z_f63_eight lin3f27_link lin3xs6_z_f27_link lin3f49_tail lin3v22_rows lin3v23_rows lin3xs6_z_v23_rows lin3w36_third lin3xs6_z_w36_third.
From L3 Require Import lin3w36_dec.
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
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation crossOf := lin3w36_row.crossOf.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Theorem child_rows_decL lowa lowb n z hh cb mg3 fr3 :
 let k:=level n in let q:=lastTurn k in
 let d:=secondD k in let r2:=initialUpper k in let x:=horizonX k in let v:=returnFields d r2 x in
 k=z+7 -> (22<=mg3<=23)%Z -> 2*dP (lin3e584_row.profile k (S z))+64<=lin3xs6_z_v23_chain.low10R lowa lowb n hh cb ->
 (Z.of_nat z<=Z.of_nat z)%Z -> lin3w36_third.childDecL n z ->
 lin3xs6_z_w36_chain.childRowsG lowa lowb n z hh cb mg3 fr3 (lin3v23_rowt.rowsFront4 (lowFr k) (fourthRow k::behindRows k z)) (lin3v22_cap.yhiOf n z)
  (thirdLowRow k::fourthRow k::behindRows k z).
Proof.
 intros k q d r2 x v Kz B LF Zc (O & N4 & NB & RD & AG).
 fold k in O,N4,NB,RD,AG.
 assert (K:7<=k) by lia.
 pose proof (extra_odd k O) as E. pose proof (rear_low k z Kz K O N4 NB) as RN. pose proof (grow3 k K O) as G3.
 pose proof (lin3z07_rows22.rear_limit n z Kz E) as RL. cbv zeta in RL. fold k in RL.
 unfold lin3xs6_z_w36_chain.childRowsG. cbv zeta. fold k.
 assert (E0:k-7-z=0) by lia. rewrite E0,Nat.add_0_r.
 set (lo:=lin3xs6_z_v23_chain.low10R lowa lowb n hh cb) in *.
 set (D:=dP (lin3e584_row.profile k (S z))) in *.
 assert (RR:rearRows k z=thirdRow k::fourthRow k::behindRows k z).
 { unfold rearRows. cbv zeta. rewrite E,E0. unfold shiftRows. rewrite List.app_nil_r. reflexivity. }
 fold k in AG,RD.
 set (hi3:=limit (upperP k)+upperP k+2+finalCall (lin3e671_law.rootDate k)/2+
   S (finalCall (lin3e671_law.rootDate k)-horizonX k)*(Pnx (upperP k)+3)+horizonX k/2+3*Pnx (upperP k)+10) in *.
 fold x in hi3.
 assert (D3:dP (d4K k 0 0 0)=PL k 3) by reflexivity.
 assert (DT:128<=D) by (destruct (origin_basic k z K ltac:(lia)) as (_ & _ & L & _);exact L).
 assert (ZD:8*z+8<=D).
 { destruct (lin3v05_band.top_facts k z Kz) as (_ & HTz & _ & _ & Hzz & _). cbv zeta in HTz. fold D in HTz. clear -HTz Hzz. lia. }
 assert (P3D:Pnx (PL k 3)<=D).
 { unfold D. rewrite lin3e684_depth.price_at. change (Pnx (PL k 3)) with (PL k 4).
   replace (4+S z) with (S z+4) by lia. rewrite <-lin3f63_eight.lift_PL. apply le_liftP. }
 pose proof (lin3f27_link.limit_mono (PL k 3) D ltac:(unfold Pnx in P3D;lia)) as LM3.
 assert (RL2:hi3+rowGrow (d4K k 0 0 0) (thirdValue k 0) (horizonY k) (thirdLength (horizonX k))+
   rowsGrow (fourthRow k::behindRows k z)+3*D+Pnx D+40<=limit (PL k 3)).
 { pose proof RL as RL'. rewrite RR,(lin3f58_third.third_row_eq k K) in RL'. unfold rowOf in RL'.
   change (rowsGrow ((d4K k 0 0 0,thirdValue k 0,horizonY k,thirdLength (horizonX k),
      returnFields (d4K k 0 0 0) (thirdValue k 0) (horizonY k))::fourthRow k::behindRows k z))
    with (rowGrow (d4K k 0 0 0) (thirdValue k 0) (horizonY k) (thirdLength (horizonX k))+
      rowsGrow (fourthRow k::behindRows k z)) in RL'.
   clear -RL'. lia. }
 set (ws:=thirdLowRow k::fourthRow k::behindRows k z).
 assert (LW:length ws=2+z).
 { unfold ws. cbn [length]. unfold behindRows. rewrite List.length_map,List.length_seq. lia. }
 assert (GR:rowsGrow ws<=rowsGrow (rearRows k z)).
 { rewrite RR,(lin3f58_third.third_row_eq k K). unfold ws,thirdLowRow,rowOf. cbv zeta. cbn [rowsGrow]. clear -G3. lia. }
 assert (RO:lin3xs6_z_v23_rowt.rowsOK4 mg3 (Pnx (Pnx (upperP k))) fr3 lo hi3 ws).
 { unfold ws.
   pose proof (guard3 k K O mg3 fr3 lo hi3 ltac:(unfold rOK;lia) ltac:(unfold rOK;lia) ltac:(clear -LF;lia) ltac:(clear -LF P3D B;lia) ltac:(clear -RL2;lia)) as G.
   assert (RV:lin3xs6_z_v23_rowt.rowsOK4
     (mg3+botMg (crossOf (d4K k 0 0 0) (thirdValue k 0) (horizonY k)))%Z (Pnx (Pnx (Pnx (upperP k))))
     (lowFr k) lo
     (hi3+rowGrow (d4K k 0 0 0) (thirdValue k 0) (S (horizonY k)) (thirdLength (horizonX k)))
     (fourthRow k::behindRows k z)).
   { pose proof (botMg_bound (crossOf (d4K k 0 0 0) (thirdValue k 0) (horizonY k))) as B3.
     apply rows_dec4.
     + lia.
     + cbn [length]. unfold behindRows. rewrite List.length_map,List.length_seq. lia.
     + clear -LF. lia.
     + cbn [length]. unfold behindRows. rewrite List.length_map,List.length_seq.
       change (Pnx (Pnx (Pnx (upperP k)))) with (PL k 4). rewrite lin3f63_eight.lift_PL.
       replace (S z+4) with (4+S z) by lia. rewrite <-lin3e684_depth.price_at. fold D. clear -LF ZD B B3. lia.
     + pose proof RL2 as RL'. clear RL. rename RL' into RL.
       pose proof (lin3f27_link.limit_mono (PL k 3) (Pnx (Pnx (Pnx (upperP k)))) ltac:(change (Pnx (Pnx (Pnx (upperP k)))) with (Pnx (PL k 3));unfold Pnx;lia)) as LM4.
       clear -RL LM4 G3. cbn [rowsGrow] in RL |- *. lia.
     + unfold fourthRow,rowOf. cbn [rowsScale]. split;[reflexivity|]. change (Pnx (Pnx (Pnx (Pnx (upperP k))))) with (PL k (5+0)).
       apply behind_scale.
     + exact (List.Forall_cons _ (lin3f59_rows.fourth_basic k ltac:(lia)) (lin3f59_rows.behind_basic k z ltac:(lia) ltac:(lia))).
     + exact RD. }
   unfold thirdLowRow. cbv zeta. cbn [lin3xs6_z_v23_rowt.rowsOK4].
   split;[reflexivity|]. split;[left;exact G|rewrite (lin3xs6_z_v23_rowt.front4_three _ _ _ _ _ _ _ _ _ G),(front3 k K O);exact RV]. }
 assert (FO:lin3v23_rowt.rowsFront4 fr3 ws=lin3v23_rowt.rowsFront4 (lowFr k) (fourthRow k::behindRows k z)).
 { unfold ws,thirdLowRow. cbv zeta. pose proof RO as RO'. unfold ws,thirdLowRow in RO'. cbv zeta in RO'. cbn [lin3xs6_z_v23_rowt.rowsOK4] in RO'.
   destruct RO' as (_ & _ & _).
   pose proof (guard3 k K O mg3 fr3 lo hi3 ltac:(unfold rOK;lia) ltac:(unfold rOK;lia) ltac:(clear -LF;lia) ltac:(clear -LF P3D B;lia) ltac:(clear -RL2;lia)) as G.
   set (us:=fourthRow k::behindRows k z). cbn [lin3v23_rowt.rowsFront4]. rewrite (lin3xs6_z_v23_rowt.front4_three _ _ _ _ _ _ _ _ _ G),(front3 k K O). reflexivity. }
 split;[exact E|]. split;[exact RN|]. split;[rewrite <-FO;exact (lin3xs6_z_v23_rowt.rows_link_of4 _ _ _ _ _ _ RO)|].
 split.
 { pose proof (lin3f63_eight.rear_scale n z Kz E) as RS. unfold rearScaleZ in RS. cbv zeta in RS. fold k in RS.
   rewrite E0,Nat.add_0_r in RS. rewrite LW. fold D in RS |- *. rewrite <-RS. f_equal. rewrite RR. cbn [length]. unfold behindRows. rewrite List.length_map,List.length_seq. lia. }
 split;[exact GR|].
 pose proof (mg_range ws mg3) as MR.
 rewrite LW in MR.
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
 - pose proof (gapAdj_le (lin3v23_rowt.rowsFront4 (lowFr k) (fourthRow k::behindRows k z)) 5) as [GA _].
   refine (ten_guard0 _ _ _ _ _ _ _ s p v0 w RA A M L (ten_word _ _ RA A M L LP) _ _ _ AG _ _ _ _ St Band Ten Exa LP).
   + unfold rOK. lia.
   + unfold rOK. lia.
   + clear -LF. lia.
   + fold D. clear -LF GA ZD MR B. lia.
   + fold D. clear -GR RL LM3. lia.
   + fold D. pose proof (lin3f27_link.limit_mono D (Pnx D) ltac:(unfold Pnx;lia)) as LM. clear -GR RL LM3 LM. lia.
   + unfold lin3v22_cap.yhiOf. cbv zeta. fold k. rewrite E0,Nat.add_0_r. fold D x hi3. clear -GR. lia.
Qed.
Local Opaque lin3e668_law.finalCall lin3e223_place.upperP.

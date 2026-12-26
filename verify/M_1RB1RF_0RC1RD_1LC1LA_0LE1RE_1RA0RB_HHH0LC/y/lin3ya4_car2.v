(* lin3ya4_car2, by hand (stage lin3ya4): THE CHILD'S ROWS FROM THREE UP WHEN ROW TWO CARRIES: row three paid with its deadline raised by one, any rows without Carry above it.
   slack k : what the raised deadline adds to the rows' growth; the head has it to spare (lin3ya4_car3).
   rows_S  : lin3xw1_rows.rows_G in the form lin3ya4_car0.RowsS.   No level cap, no width, no test. *)
From L3 Require lin3ya4_car0 lin3ya4_car1 lin3ya8_z_xt0_krow.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ya8_z_xt0_krow lin3xs6_z_v23_rowt lin3xu0_level lin3xu0_row lin3e768_choose lin3z07_rows22 lin3v05_band lin3v22_cap lin3e684_depth lin3f63_eight lin3xs6_z_v23_chain lin3e671_law lin3e668_law lin3e223_place lin3f27_fold lin3f27_link lin3e714_train lin3e584_row lin3e221_loop.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e20_zone lin3e38_lvl lin3xu0_state lin3xv6_kind lin3xv6_link lin3xw1_row.
From L3 Require Import lin3xw1_rows.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation rowsLink4 := lin3xs6_z_v23_rowt.rowsLink4.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation liftP := lin3f27_fold.liftP.
Local Notation limit := lin3e714_train.limit.
Local Notation level := lin3e221_loop.level.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e223_place lin3e671_law lin3e668_law lin3e221_loop lin3e437_six lin3e554_source lin3e653_start lin3e565_tail lin3e725_tag lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f34_entry lin3f34_rows lin3f35_data lin3f49_tail lin3f50_ten lin3xs6_z_f50_ten lin3e584_row lin3e684_depth lin3f55_class lin3e735_train lin3e735_read lin3e640_edge lin3e640_stop lin3e762_edge lin3f59_rows lin3v22_rows lin3f31_ten lin3xs6_z_f10_guard.
Local Open Scope nat_scope.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Definition slack (k:nat) : nat := dP (rD k 1)+3+rM k 1.
Definition raisedVs (k z:nat) : list lin3f27_fold.rowD := rowV k 1 true Paid::kidVs k 2 (S z).
Theorem rows_S la lb n z hh cb mg3 : let k:=level n in k=z+7 -> 1<=z -> (22<=mg3<=23)%Z -> 2*dP (lin3e584_row.profile k (S z))+64<=lin3xs6_z_v23_chain.low10R la lb n hh cb ->
 Plain k 1 (2+z) -> kindOf k 1=Paid -> raisedOK k 1 -> kidFs k 1 (2+z) FE=F1 ->
 lin3ya4_car0.RowsS la lb (slack k) n z hh cb mg3 FE F1 (lin3v22_cap.yhiOf n z) (raisedVs k z).
Proof.
 intros k Kz Z1 B LF G Pd Rs Fo. assert (K:7<=k) by lia.
 assert (Ex0:lin3e768_choose.extra k=false) by (apply (extra_no k K ltac:(rewrite Pd;discriminate));exact (proj2 (G 1 ltac:(lia)))).
 pose proof (rear_old k z K Kz Ex0) as RR.
 pose proof (lin3z07_rows22.rear_limit n z Kz Ex0) as RL. cbv zeta in RL. fold k in RL.
 unfold lin3ya4_car0.RowsS. cbv zeta. fold k. assert (E0:k-7-z=0) by lia. rewrite E0,Nat.add_0_r.
 set (lo:=lin3xs6_z_v23_chain.low10R la lb n hh cb) in *. set (D:=dP (lin3e584_row.profile k (S z))) in *.
 set (hi3:=limit (upperP k)+upperP k+2+finalCall (lin3e671_law.rootDate k)/2+S (finalCall (lin3e671_law.rootDate k)-horizonX k)*(Pnx (upperP k)+3)+horizonX k/2+3*Pnx (upperP k)+10) in *.
 assert (DT:128<=D) by (destruct (origin_basic k z K ltac:(lia)) as (_ & _ & L & _);exact L).
 assert (ZD:8*z+8<=D).
 { destruct (lin3v05_band.top_facts k z Kz) as (_ & HTz & _ & _ & Hzz & _). cbv zeta in HTz. fold D in HTz. clear -HTz Hzz. lia. }
 assert (P3D:Pnx (PL k 3)<=D).
 { unfold D. rewrite lin3e684_depth.price_at. change (Pnx (PL k 3)) with (PL k 4). replace (4+S z) with (S z+4) by lia. rewrite <-lin3f63_eight.lift_PL. apply le_liftP. }
 pose proof (lin3f27_link.limit_mono (PL k 3) D ltac:(unfold Pnx in P3D;lia)) as LM3.
 set (sl:=slack k) in *.
 assert (SH:sl<=hi3).
 { unfold sl,slack. change (dP (rD k 1)) with (Pnx (Pnx (upperP k))). unfold hi3. assert (E4:Pnx (Pnx (upperP k))=4*Pnx (upperP k)+8) by (unfold Pnx;lia). rewrite E4.
   assert (Hm:rM k 1<=horizonX k/2) by (change (rM k 1) with (lin3e565_tail.thirdLength (horizonX k));unfold lin3e565_tail.thirdLength;apply Nat.div_le_lower_bound;[lia|];pose proof (Nat.Div0.mul_div_le (horizonX k-9) 4);lia).
   pose proof (Nat.mul_le_mono_r 1 (S (finalCall (lin3e671_law.rootDate k)-horizonX k)) (Pnx (upperP k)+3) ltac:(lia)) as MM. revert MM. generalize (S (finalCall (lin3e671_law.rootDate k)-horizonX k)*(Pnx (upperP k)+3)). intros AA MM. clear -Hm MM. lia. }
 set (ws:=raisedVs k z). assert (LW:length ws=2+z) by (unfold ws,raisedVs,kidVs;cbn [length];rewrite List.length_map,List.length_seq;reflexivity).
 assert (Fs:Facts k 1 (rowsK k 1 (2+z))) by (apply facts_K;intros i I1;exact (proj1 (G i I1))).
 assert (Eq:rowsV k 1 true (rowsK k 1 (2+z))=ws).
 { change (2+z) with (S (S z)). rewrite rowsK_S. cbn [rowsV]. cbv zeta. rewrite Pd. cbn [isCarry]. unfold ws,raisedVs. f_equal. apply vs_is. intros i I1. exact (proj2 (G i ltac:(lia))). }
 assert (GR:rowsGrow ws<=rowsGrow (rearRows k z)+sl).
 { rewrite RR. pose proof (lin3xu0_level.rowsV_grow k _ K 1 true Fs) as Gr. rewrite rowsK_len,Eq in Gr. change (2+z) with (S (S z)) in Gr at 2. rewrite rowsK_S in Gr. cbn [lin3xu0_level.costs lin3xu0_level.cost] in Gr. rewrite Pd in Gr. cbn [isCarry] in Gr.
   rewrite (costs_none k _ 2 (none_of k (S z) 2 (fun i I1=>proj2 (G i ltac:(clear -I1;lia))))),Nat.add_0_r in Gr. exact Gr. }
 assert (G3:rowsGrow (kidVs k 2 (S z))+lin3f27_link.rowGrow (rD k 1) (rR k 1) (rU k 1) (rM k 1)<=rowsGrow (rearRows k z)).
 { rewrite RR. pose proof (lin3xu0_level.rowsV_grow k _ K 2 false (facts_K k (S z) 2 (fun i I1=>proj1 (G i ltac:(lia))))) as Gr. rewrite rowsK_len,(costs_none k _ 2 (none_of k (S z) 2 (fun i I1=>proj2 (G i ltac:(clear -I1;lia))))),(vs_is k (S z) 2 (fun i I1=>proj2 (G i ltac:(clear -I1;lia)))),Nat.add_0_r in Gr.
   change (List.seq 1 (2+z)) with (1::List.seq 2 (S z)). cbn [List.map]. unfold lin3xu0_level.oldV at 1. cbn [lin3f27_fold.rowsGrow]. lia. }
 assert (RL2:hi3+rowsGrow (rearRows k z)+3*D+Pnx D+40<=limit (PL k 3)) by (clear -RL;lia).
 assert (E3:dP (rD k 1)=PL k 3) by reflexivity.
 split;[exact Ex0|]. split;[exact SH|]. split.
 { rewrite <-Fo. change (Pnx (Pnx (upperP k))) with (dP (rD k 1)). change (kidFs k 1 (2+z) FE) with (kidFs k 2 (S z) (kidF k 1 FE)).
   destruct (G 1 ltac:(lia)) as (G1 & _). assert (LL:PL k 4<=liftP (S z) (PL k 4)) by apply le_liftP.
   assert (ED:liftP (S z) (PL k 4)=D) by (rewrite lin3f63_eight.lift_PL;replace (S z+4) with (4+S z) by lia;rewrite <-lin3e684_depth.price_at;reflexivity).
   pose proof (lin3ya4_car1.raised_link k 1 K ltac:(lia) G1 Pd Rs mg3 lo (hi3-sl) ltac:(lia) ltac:(clear -LF;lia) ltac:(rewrite E3;change (Pnx (PL k 3)) with (PL k 4);clear -LF ED LL ZD B;lia)
     ltac:(rewrite E3;change (PL k 3+3+rM k 1) with sl;clear -RL2 G3 SH;lia)) as L1.
   unfold ws,raisedVs. unfold rowV,lim in L1|-*. cbv zeta in L1|-*. refine (lin3ya8_z_xt0_krow.link4_cons mg3 _ _ _ _ _ FE _ _ lo (hi3-sl) _ L1 _).
   match goal with |- context[lin3f27_link.botMg ?v] => pose proof (lin3f27_fold.botMg_bound v) as Bm end.
   assert (Gr1:lin3f27_link.rowGrow (rD k 1) (rR k 1) (rU k 1) (S (rM k 1))<=lin3f27_link.rowGrow (rD k 1) (rR k 1) (rU k 1) (rM k 1)+sl).
   { unfold sl,slack. apply lin3xu0_level.raise_grow. pose proof G1 as (_ & F & _). rewrite Pd in F. exact (Nat.lt_le_incl _ _ (proj1 F)). }
   change (Pnx (dP (rD k 1))) with (dP (rD k 2)). apply (kid_links k K);[lia|intros i I1;exact (G i ltac:(lia))|lia|clear -LF;lia| |].
   - change (dP (rD k 2)) with (PL k 4). rewrite ED. clear -LF ZD B Bm. lia.
   - change (dP (rD k 2)) with (PL k 4). pose proof (lin3f27_link.limit_mono (PL k 3) (PL k 4) ltac:(change (PL k 4) with (Pnx (PL k 3));unfold Pnx;lia)) as LM. clear -RL2 G3 Gr1 SH LM. lia. }
 split.
 { rewrite LW. change (Pnx (Pnx (upperP k))) with (PL k 3). rewrite lin3f63_eight.lift_PL. replace (2+z+3) with (4+S z) by lia. rewrite <-lin3e684_depth.price_at. reflexivity. }
 split;[exact GR|]. pose proof (mg_range ws mg3) as MR. rewrite LW in MR.
 destruct (origin_basic k z K ltac:(lia)) as (A & M & L & _). destruct (both_regular k (S z) ltac:(lia)) as [RA _].
 intros w Ex. assert (Ex2:=Ex). unfold tenFull in Ex2. cbv zeta in Ex2. rewrite Nat.add_0_r in Ex2. change (lastPhase 0) with 3 in Ex2. destruct Ex2 as (s & p & v0 & St & Band & Ten & Exa & LP).
 split.
 - pose proof (ten_form _ _ v0 w Ten Exa) as F.
   assert (Tg:pricesFit (lin3e584_row.profile k (S z)) (originR k z) 10 5).
   { refine (original_prices _ _ 10 A (Nat.lt_0_succ 9) (marker_room _ RA M) _).
     pose proof (LP : lastPrices (lin3e584_row.profile k (S z)) (originR k z) 3) as LP3. destruct LP3 as [_ V]. exact (V 9 ltac:(lia)). }
   destruct Tg as [Len _]. rewrite F. do 4 eexists. split;[reflexivity|]. rewrite last_length,Len. reflexivity.
 - refine (ten_guard0 _ _ _ F1 _ _ _ s p v0 w RA A M L (ten_word _ _ RA A M L LP) _ _ _ eq_refl _ _ _ _ St Band Ten Exa LP).
   + unfold rOK. lia.
   + unfold rOK. lia.
   + clear -LF. lia.
   + fold D. cbn [gapAdj]. clear -LF ZD MR B. lia.
   + fold D. clear -GR RL2 LM3 SH. lia.
   + fold D. pose proof (lin3f27_link.limit_mono D (Pnx D) ltac:(unfold Pnx;lia)) as LM. clear -GR RL2 LM3 LM SH. lia.
   + unfold lin3v22_cap.yhiOf. cbv zeta. fold k. rewrite E0,Nat.add_0_r. fold D hi3. clear -GR SH. lia.
Qed.

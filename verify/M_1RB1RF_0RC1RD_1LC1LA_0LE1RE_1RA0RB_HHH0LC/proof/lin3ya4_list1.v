From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e259_to_i38_budget e289_to_f80_f31_ten
 e30_to_e40_chk e343_to_e695_law e38_to_e579_speed e437_to_e566_core e445_to_i49_final e491_to_e706_join e565_to_exv_law e585_to_e684_depth
 e586_to_e762_edge e648_to_x93_return e649_to_ya6_rows e714_to_x04_gap e725_space_to_space e734_to_i48_rear e735_to_xv5_poly e736_to_x05_slot
 e742_to_v05_band e756_to_i22_rear e772_to_xu8_three e786_to_v10_fold ex1_to_ya1_cond ex7_to_ya4_car2 exv_to_yb1_paid f17_to_h93_rows f29_to_v23_size
 f55_to_w32_cstop f56_to_xe5_cut xe2_to_xs4_rows xq3_to_ya4_car3 xs7_to_xw4_visit xv4_to_ya4_high0 xw9_eight_to_top xy4_to_zh5_dates xy6_prod_to_prod.
From BusyCoq Require BB62 TM.
From L3 Require lin3e9_unit lin3xy6_olds.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3e41_tow lin3e221_loop.
Import lin3r_rules lin3e41_tow lin3e41_fin lin3e20_zone lin3e38_lvl lin3xu0_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3xv4_state lin3ya6_lcover
 lin3xz1_state lin3e223_place lin3e671_law lin3e668_law lin3e221_loop lin3e437_six lin3e554_source lin3e653_start lin3e565_tail lin3e725_tag
 lin3f27_fold lin3f27_link lin3f34_entry lin3f34_rows lin3f49_tail lin3f50_ten lin3e584_row lin3e684_depth lin3f55_class lin3e735_train lin3e735_read
 lin3e640_stop lin3e762_edge lin3f59_rows lin3v22_rows lin3f31_ten lin3f10_guard.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate
 lin3e729_caller.returnFields.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Local Notation rD := lin3xu0_row.rD.
Local Notation rM := lin3xu0_row.rM.
Local Notation rowsX := lin3xz1_grow.rowsX.
Local Notation tot := lin3xz1_grow.tot.
Local Notation cost := lin3xu0_level.cost.
Local Notation olds := lin3xy6_olds.olds.
Local Notation ChildOK := lin3ya4_list0.ChildOK.
Local Notation Walked := lin3ya4_list0.Walked.
Local Notation limit := lin3e714_train.limit.
Local Notation low10R := lin3v23_chain.low10R.
Local Notation RowsB := lin3xy6_step.RowsB.
(* The child step over any list of rows from three up in the states of lin3ya4_list0.
   CleanC : every such row has the entry's facts (lin3xz1_state.xFact) and is walked by the child (ChildOK); the row above a carry is ChildUp; the last
   front is F1. Nothing is asked of row two (index 0), nor of the date or the price of the row above a carry.
   pass_C : the entry passes the rows; extras_small : their extra turns cost at most a sixteenth of the top row; rows_C, step_C, step_calm : the walk of
   the rows and the step. *)
Section Prod.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 1<=z.
Let Z1 : 1<=z := Z2.
Lemma k7p : 7<=k. Proof. clear -Kz. lia. Qed.
Variable sts : nat->xstate.
Definition CleanC : Prop := (forall i,1<=i<3+z -> xFact k i (sts i) /\ ChildOK k i (sts i)) /\ (forall i,xCarry (sts i)=true -> i<3+z -> S i<=z) /\ (forall j,1<=j<3+z -> xCarry (sts j)=true -> lin3ya4_list0.CarryC k j sts) /\
 forall b f,lin3ya4_list0.clast k sts 1 b (2+z) f=F1.
Hypothesis Cl : CleanC.
Theorem pass_C : lin3xv4_entry.PassL n0 z (xrowsB k 1 false (rowsX k sts 1 (2+z))).
Proof.
 pose proof Cl as (G & N & A & _). intros R c Start.
 assert (Lk:lin3xz1_pass.linked k 1 (rowsX k sts 1 (2+z))).
 { apply lin3ya4_list0.linkedC. intros i I E. pose proof (N i E ltac:(lia)) as Lo. split;[lia|]. exact (proj1 (A i ltac:(lia) E)). }
 assert (Fs:xFacts k 1 (rowsX k sts 1 (2+z))).
 { apply lin3ya4_list0.factsC. intros i I. split;[exact (proj1 (G i ltac:(lia)))|]. pose proof (lin3xw3_low.date_floor k z i Kz ltac:(lia)). lia. }
 exact (lin3xz1_pass.pass_all n z (rowsX k sts 1 (2+z)) R c Kz (lin3xz1_grow.rowsX_len k sts 1 (2+z)) Lk Fs Start).
Qed.
Definition extras : nat := xcosts k 2 (xCarry (sts 1)) (rowsX k sts 2 (S z)).
Lemma extras_small : extras<=tot k (S z) /\ 16*tot k (S z)<=dP (profile k (S z)).
Proof.
 pose proof Cl as (G & N & A & _). pose proof k7p as K. split.
 - unfold extras. pose proof (lin3xz1_grow.costs_tot k sts z N (S z) 2 (xCarry (sts 1)) ltac:(lia) ltac:(intros Hc _;exact (N 1 Hc ltac:(lia)))) as Q. lia.
 - pose proof (lin3xz1_grow.tot_small k z (PeanoNat.Nat.lt_le_incl _ _ K) (lin3xv6_cover.c24 n0 z Kz) ltac:(lia)) as B.
   destruct (lin3xs4_rows.scale_big n0 z Kz (Nat.lt_le_incl _ _ Z1)) as (_ & TC).
   assert (S4:dP (profile k (S z))=Pnx (Pnx (Pnx (dP (rD k z))))) by (rewrite (lin3xu0_row.row_size k z (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia));reflexivity).
   rewrite S4 in TC|-*. unfold Pnx in *. lia.
Qed.
(* the extras and row four's marker in one number (at level 8 the marker alone is over the total) *)
Lemma extras_room : exists e,extras<=e /\ cost k 2 true<=e /\ 16*e<=dP (profile k (S z))+4000.
Proof.
 destruct extras_small as (X1 & X3). pose proof k7p as K. destruct (Nat.eq_dec z 1) as [Ez|Nz].
 - exists (Nat.max (tot k (S z)) (cost k 2 true)). split;[lia|]. split;[lia|].
   assert (C2:16*cost k 2 true<=dP (profile k (S z))+4000).
   { assert (E8:k=8) by lia. unfold lin3xu0_level.cost.
     assert (S4:dP (profile k (S z))=Pnx (Pnx (dP (rD k 2)))) by (rewrite Ez,(lin3xu0_row.row_size k 2 (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia));reflexivity).
     assert (M2:rM k 2=207) by (rewrite E8;change 2 with (S 1);rewrite lin3xw9_eight.rM_S,(proj1 (proj2 lin3xw9_top.dates8));reflexivity).
     rewrite S4,M2. unfold Pnx. lia. }
   lia.
 - exists (tot k (S z)). split;[exact X1|]. split;[|lia].
   pose proof (lin3xz1_grow.tot_mono k 3 (S z) ltac:(lia)) as Q. change (tot k 3) with (0+cost k 0 true+cost k 1 true+cost k 2 true) in Q. lia.
Qed.
Theorem rows_C la lb hh cb mg3 fr3 (b:bool) : (22<=mg3<=23)%Z -> 2*dP (profile k (S z))+64<=low10R la lb n hh cb -> Walked k 1 b fr3 (sts 1) ->
 exists mgo gB,RowsB la lb (cost k 1 b) extras n z hh cb mg3 fr3 mgo gB (xrowsB k 1 b (rowsX k sts 1 (2+z))).
Proof.
 intros B LF Rs. pose proof Cl as (G & N & A & Td). pose proof k7p as K. destruct extras_small as (Xt & Xs).
 pose proof (lin3xy6_olds.old_limit n z Kz) as RL. cbv zeta in RL.
 unfold lin3xy6_step.RowsB. cbv zeta.
 set (lo:=low10R la lb n hh cb) in *. set (D:=dP (profile k (S z))) in *.
 set (hi3:=limit (upperP k)+upperP k+2+finalCall (lin3e671_law.rootDate k)/2+S (finalCall (lin3e671_law.rootDate k)-horizonX k)*(Pnx (upperP k)+3)+horizonX k/2+3*Pnx (upperP k)+10) in *.
 assert (DT:128<=D) by (destruct (origin_basic k z (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(clear - Kz Z2;lia)) as (_ & _ & L & _);exact L).
 assert (ZD:8*z+8<=D).
 { destruct (lin3v05_band.top_facts k z Kz) as (_ & HTz & _ & _ & Hzz & _). cbv zeta in HTz. fold D in HTz. clear -HTz Hzz. lia. }
 assert (P3D:Pnx (PL k 3)<=D).
 { unfold D. rewrite lin3e684_depth.price_at. change (Pnx (PL k 3)) with (PL k 4). replace (4+S z) with (S z+4) by lia. rewrite <-lin3f63_eight.lift_PL. apply le_liftP. }
 pose proof (lin3f27_link.limit_mono (PL k 3) D ltac:(unfold Pnx in P3D;lia)) as LM3.
 set (sl:=cost k 1 b) in *.
 assert (SH:sl<=hi3).
 { unfold sl. apply (Nat.le_trans _ (cost k 1 true)); [destruct b;[apply le_n|apply Nat.le_0_l]|]. unfold cost,lin3xu0_level.cost. change (dP (rD k 1)) with (Pnx (Pnx (upperP k))). unfold hi3. assert (E4:Pnx (Pnx (upperP k))=4*Pnx (upperP k)+8) by (unfold Pnx;lia). rewrite E4.
   assert (Hm:rM k 1<=horizonX k/2) by (change (rM k 1) with (lin3e565_tail.thirdLength (horizonX k));unfold lin3e565_tail.thirdLength;apply Nat.div_le_lower_bound;[(clear;lia)|];pose proof (Nat.Div0.mul_div_le (horizonX k-9) 4);(clear - H Kz Z2;lia)).
   pose proof (Nat.mul_le_mono_r 1 (S (finalCall (lin3e671_law.rootDate k)-horizonX k)) (Pnx (upperP k)+3) ltac:(lia)) as MM. revert MM. generalize (S (finalCall (lin3e671_law.rootDate k)-horizonX k)*(Pnx (upperP k)+3)). intros AA MM. clear -Hm MM. lia. }
 assert (E3:dP (rD k 1)=PL k 3) by reflexivity.
 assert (Gw:lin3ya4_list0.grewC k sts 1 b (2+z)=olds k z+sl+extras).
 { unfold lin3ya4_list0.grewC,lin3xy6_olds.olds,extras,sl. change (2+z) with (S (S z)) at 2. rewrite lin3xz1_grow.rowsX_S. cbn [xcosts]. lia. }
 assert (Lf:liftP (2+z) (dP (rD k 1))=D).
 { rewrite E3,lin3f63_eight.lift_PL. replace (2+z+3) with (4+S z) by lia. rewrite <-lin3e684_depth.price_at. reflexivity. }
 assert (RL2:hi3+olds k z+3*D+Pnx D+40<=limit (PL k 3)) by exact RL.
 assert (Up:forall i,i<=z -> rM k i<=tot k (S z)).
 { intros i I. pose proof (lin3xz1_grow.tot_mono k (S i) (S z) ltac:(lia)) as Q. change (tot k (S i)) with (tot k i+cost k i true) in Q. unfold lin3xu0_level.cost in Q. lia. }
 assert (Ca:forall i,1<=i -> S i<1+(2+z) -> xCarry (sts i)=true -> lin3ya4_list0.CarryC k i sts /\ rM k (S i)<=tot k (S z)).
 { intros i I1 I2 E. pose proof (N i E ltac:(lia)) as Lo. exact (conj (A i ltac:(clear - I1 Lo;lia) E) (Up (S i) Lo)). }
 destruct (lin3ya4_list0.rows_linkC k sts K (tot k (S z)) (2+z) 1 b fr3 mg3 lo (hi3-sl) ltac:(clear - Kz;lia) (fun i I=>proj2 (G i ltac:(clear - I;lia))) Ca (fun _=>conj Rs (fun _=>Up 1 ltac:(clear - Z1;lia))) ltac:(clear - B;lia) ltac:(clear -LF;lia)
   ltac:(rewrite Lf;clear -LF ZD B;lia) ltac:(rewrite Gw,E3;clear -RL2 Xt Xs SH;lia)) as (mgo & Mo & L1).
 rewrite (Td b fr3),Lf,Gw in L1.
 exists mgo,(olds k z+sl+extras).
 split;[exact SH|]. split;[unfold rOK;lia|]. split;[exact L1|]. split;[apply le_n|].
 destruct (origin_basic k z (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia)) as (A0 & M & L & _). destruct (both_regular k (S z) ltac:(lia)) as [RA _].
 intros w Ex. assert (Ex2:=Ex). unfold tenFull in Ex2. cbv zeta in Ex2. destruct Ex2 as (s & p & v0 & St & Band & Ten & Exa & LP).
 split.
 - pose proof (ten_form _ _ v0 w Ten Exa) as F.
   assert (Tg:pricesFit (profile k (S z)) (originR k z) 10 5).
   { refine (original_prices _ _ 10 A0 (Nat.lt_0_succ 9) (marker_room _ RA M) _).
     pose proof (LP : lastPrices (profile k (S z)) (originR k z) 3) as LP3. destruct LP3 as [_ V]. exact (V 9 ltac:(lia)). }
   destruct Tg as [Len _]. rewrite F. do 4 eexists. split;[reflexivity|]. rewrite last_length,Len. reflexivity.
 - refine (ten_guard0 _ _ _ F1 _ _ _ s p v0 w RA A0 M L (ten_word _ _ RA A0 M L LP) _ _ _ eq_refl _ _ _ _ St Band Ten Exa LP).
   + unfold rOK. lia.
   + unfold rOK. lia.
   + clear -LF. lia.
   + fold D. cbn [gapAdj]. clear -LF ZD Mo B. lia.
   + fold D. clear -RL2 LM3 SH Xt Xs P3D. assert (Q:limit (PL k 3)+D<=limit D) by (unfold lin3e714_train.limit;rewrite !Nat.pow_2_r;unfold Pnx in P3D;clear -P3D;nia). lia.
   + fold D. pose proof (lin3f27_link.limit_mono D (Pnx D) ltac:(unfold Pnx;lia)) as LM. clear -RL2 LM3 LM SH Xt Xs P3D. assert (Q:limit (PL k 3)+D<=limit D) by (unfold lin3e714_train.limit;rewrite !Nat.pow_2_r;unfold Pnx in P3D;clear -P3D;nia). lia.
   + unfold lin3xy6_step.yhiO. cbv zeta. fold D hi3. clear -SH. lia.
Qed.
Definition Step : Prop := forall src:Q*tape,c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src -> lin3xs4_kid.lineStep n z src.
Hypothesis K4 : k mod 4=0.
Lemma step_C la lb hh cb TD rc mg fr b : (22<=mg<=23)%Z -> lin3xs4_kid.sizes n hh cb -> rc<=6*P+18 -> Walked k 1 b fr (sts 1) ->
 lin3xy6_step.CrossB n TD (xrowsB k 1 false (rowsX k sts 1 (2+z))) (xrowsB k 1 b (rowsX k sts 1 (2+z))) -> lin3ya4_car0.HeadS la lb (cost k 1 b) n TD hh rc cb mg fr -> Step.
Proof.
 intros Mg Sz Rc Rs Cr Head src Start Nx. destruct extras_room as (e8 & X1 & X2 & X3).
 destruct (rows_C la lb hh cb mg fr b Mg (lin3v23_low.low_floorR la lb n z hh cb Kz (proj2 (proj2 Sz))) Rs) as (mgo & gB & Rw).
 destruct (lin3xy6_step.step_B la lb _ _ n0 z TD hh rc cb mg fr mgo gB _ _ src Kz K4 Z1 (proj2 (proj1 Sz)) Rc (proj2 Sz) Cr e8 X1 X2 X3 Head Rw pass_C Start Nx) as (d & R & Ou & Hd).
 exists d. split;[exact R|]. unfold lin3x32_frame.lineEntry. do 5 eexists. split;[exact Ou|exact Hd].
Qed.
(* row two without a carry: root, stop and row two as one argument *)
Theorem step_calm : lin3xy6_prod.HeadAt n0 -> Step.
Proof.
 intros (la & lb & hh & cb & TD & rc & mg & fr & Mg & Sz & Rc & Site & Head).
 refine (step_C la lb hh cb TD rc mg fr false Mg Sz Rc (proj2 (proj1 Cl 1 ltac:(lia)) fr) (fun U c Bt=>Site _ c Bt) _).
 intros U h a t g R Fb Td Pay. destruct (Head U h a t g R Fb Td Pay) as (e & y & o & l & R1 & R2 & R3 & (W1 & W2) & W3 & D). exists e,y,o,l.
 split;[exact R1|]. split;[exact R2|]. split;[exact R3|]. change (cost k 1 false) with 0. rewrite Nat.sub_0_r,Nat.add_0_r. exact (conj (conj W1 W2) (conj W3 D)).
Qed.
End Prod.

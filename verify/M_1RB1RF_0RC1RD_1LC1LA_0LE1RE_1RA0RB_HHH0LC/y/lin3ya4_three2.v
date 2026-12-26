(* lin3ya4_three2 (stage lin3ya4; rows_E is lin3xw1_rows.rows_G adapted by work/lin3ya4/gen_three2.py): THE ROWS OF THE CHILD WITH ROW THREE UNPAID AT A DATE 2 mod 4 (Spent).
   rear_spent : the stop's rows are then row three from its next date, and the old rows above it (lin3e768_choose.extra k = true, no carry).
   cap_spent  : they grow no more than in the old case: lin3ya4_cap0.rearCap.   rows_E : the rows as a link: lin3ya4_three1.RowsE 0.
   No level cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3v22_rows lin3f55_class lin3f59_rows lin3e640_edge lin3e640_stop lin3e735_train lin3e725_tag lin3i48_shape lin3xw1_row lin3ya4_gen lin3ya4_genp lin3ya4_prop lin3ya8_z_xt0_krow lin3xs6_z_v23_rowt lin3v23_rowt lin3xt0_knum lin3xu0_level lin3xu8_pass lin3ya8_z_xu8_entry lin3xv6_cover lin3xv6_kind lin3xv6_link lin3xu0_row lin3xu0_state lin3v23_low lin3xs4_kid lin3w48_c_w14_dec lin3e768_choose lin3e786_test lin3z07_rows22 lin3v05_band lin3v22_cap lin3e684_depth lin3f63_eight lin3f58_third lin3f34_entry lin3f34_rows lin3xe2_rows lin3xs6_z_v23_chain lin3e671_law lin3e668_law lin3e223_place lin3i48_level lin3f27_fold lin3f27_link lin3e714_train lin3xs6_z_f10_guard lin3f50_ten lin3xs6_z_f50_ten lin3f49_tail lin3f35_data lin3e735_read lin3e762_edge lin3e584_row lin3e221_loop lin3e653_start lin3ya0_width.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e20_zone lin3e38_lvl lin3xu0_state lin3xv6_kind lin3xv6_link lin3xw1_row.
Import ListNotations.
From L3 Require lin3xw1_rows lin3ya4_cap0 lin3ya4_three0b lin3ya4_three1 lin3w54_third lin3xu0_arrive lin3v06_grow lin3v05_step lin3e775_choice lin3e767_paid.
From L3 Require Import lin3xw1_rows.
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
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e223_place lin3e671_law lin3e668_law lin3e221_loop lin3e437_six lin3e554_source lin3e653_start lin3e565_tail lin3e725_tag lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f34_entry lin3f34_rows lin3f35_data lin3f49_tail lin3f50_ten lin3xs6_z_f50_ten lin3e584_row lin3e684_depth lin3f55_class lin3e735_train lin3e735_read lin3e640_edge lin3e640_stop lin3e762_edge lin3f59_rows lin3v22_rows lin3f31_ten lin3xs6_z_f10_guard.
Local Open Scope nat_scope.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Lemma grow_cons (w:rowD) ws : rowsGrow (w::ws)=rowsGrow [w]+rowsGrow ws.
Proof. change (w::ws) with ([w]++ws). apply lin3xe2_rows.grow_app. Qed.
Lemma spent_is k : 7<=k -> Fact k 1 Spent -> lin3w54_third.thirdSpent k /\ rowV k 1 false Spent=lin3f34_rows.paidRow k.
Proof.
 intros K F. destruct (lin3xu0_arrive.three_same k Spent K ltac:(discriminate) F) as (E & [S3|(Ex & _)]).
 - split;[exact S3|]. rewrite E. unfold lin3xe2_rows.row3. rewrite (lin3w54_third.extra_even k S3). reflexivity.
 - exfalso. cbn [Fact] in F. cbv zeta in F. destruct F as (Ev & _). destruct Ev as (Ev & J & _ & _ & Tl & _).
   unfold lin3e768_choose.extra,lin3e768_choose.missing in Ex. cbv zeta in Ex. change (horizonY k) with (rU k 1) in Ex. change (thirdLength (horizonX k)) with (rM k 1) in Ex.
   change (lin3e570_row.rowPrice (d4K k 0 0 0) (lin3e566_law.thirdValue k 0) (rU k 1)) with (lin3e570_row.rowPrice (rD k 1) (rR k 1) (rU k 1)) in Ex. change (dP (d4K k 0 0 0)) with (dP (rD k 1)) in Ex.
   rewrite (proj2 (Nat.ltb_lt (rU k 1) (rM k 1)) ltac:(lia)) in Ex. rewrite (proj2 (Nat.eqb_eq _ _) Ev) in Ex. rewrite (proj2 (Z.ltb_lt _ _) Tl) in Ex. discriminate Ex.
Qed.
Lemma rear_spent k z : 7<=k -> k=z+7 -> Fact k 1 Spent -> lin3f34_entry.rearRows k z=rowV k 1 false Spent::List.map (lin3xu0_level.oldV k) (List.seq 2 (S z)).
Proof.
 intros K Kz F. destruct (spent_is k K F) as (S3 & E). rewrite E. unfold lin3f34_entry.rearRows. cbv zeta. rewrite (lin3w54_third.extra_even k S3),(lin3w54_third.short_even k S3),(lin3w54_third.carry_even k S3).
 replace (k-7-z) with 0 by lia. unfold lin3f34_rows.shiftRows. rewrite List.app_nil_r. rewrite <-(map_two _ _ (above_old k) (S z) 0). cbn [List.seq List.map]. rewrite <-List.seq_shift,List.map_map. reflexivity.
Qed.
Theorem cap_spent n z : level n=z+7 -> Fact (level n) 1 Spent -> lin3ya4_cap0.rearCap n z.
Proof.
 intros Kz F. set (k:=level n) in *. assert (K:7<=k) by lia. unfold lin3ya4_cap0.rearCap. cbv zeta. fold k. rewrite (rear_spent k z K Kz F).
 pose proof (lin3xu0_level.rowV_grow k 1 false Spent K F) as G3. cbn [lin3xu0_level.cost] in G3.
 pose proof (lin3v06_grow.grow_all n z Kz) as G. unfold lin3v05_step.growCap in G. cbv zeta in G. fold k in G.
 destruct (lin3e668_law.final_bounds k (rootDate k) K (lin3e671_law.root_date k K)) as [XF _]. cbv zeta in XF.
 assert (Ab:lin3i48_shape.rowsOf k z=lin3i48_shape.secondRow k::List.map (lin3xu0_level.oldV k) (List.seq 1 (2+z))).
 { unfold lin3i48_shape.rowsOf. f_equal. rewrite <-lin3v22_cap.behind_above. change (lin3i48_shape.thirdRow k) with (lin3f34_rows.thirdRow k). change (lin3i48_shape.fourthRow k) with (lin3f34_rows.fourthRow k).
   rewrite (third_old k K). change (List.map (lin3xu0_level.oldV k) (List.seq 1 (2+z))) with (lin3xu0_level.oldV k 1::List.map (lin3xu0_level.oldV k) (List.seq 2 (S z))). f_equal.
   rewrite <-(map_two _ _ (above_old k) (S z) 0). cbn [List.seq List.map]. rewrite <-List.seq_shift,List.map_map. reflexivity. }
 rewrite Ab in G. change (List.map (lin3xu0_level.oldV k) (List.seq 1 (2+z))) with (lin3xu0_level.oldV k 1::List.map (lin3xu0_level.oldV k) (List.seq 2 (S z))) in G.
 rewrite (grow_cons (lin3i48_shape.rootRow k)),(grow_cons (lin3i48_shape.secondRow k)),(grow_cons (lin3xu0_level.oldV k 1)) in G. rewrite (grow_cons (rowV k 1 false Spent)).
 set (rest:=rowsGrow (List.map (lin3xu0_level.oldV k) (List.seq 2 (S z)))) in *. set (g1:=rowsGrow [lin3xu0_level.oldV k 1]) in *. set (gs:=rowsGrow [rowV k 1 false Spent]) in *.
 unfold lin3i48_shape.rootRow,lin3i48_shape.secondRow in G. cbv zeta in G. cbn [lin3f27_fold.rowsGrow] in G.
 change (dP (lin3e257_measured.lowD k 3)) with (upperP k) in G. unfold lin3f27_link.rowGrow in G. rewrite lin3i49_rows.dp2 in G.
 set (C:=rootDate k) in *. set (m:=finalCall C) in *. set (x:=horizonX k) in *. replace (S m-x) with (S (m-x)) in G by lia.
 revert G G3. generalize (S (m-x)*(Pnx (upperP k)+3)),((S (S (lin3e699_guard.lastTurn k))-C)*(upperP k+3)). clearbody rest g1 gs. clear. intros. lia.
Qed.
Theorem rows_E la lb n z hh cb mg3 fr3 : let k:=level n in k=z+7 -> 1<=z -> (22<=mg3<=23)%Z -> 2*dP (lin3e584_row.profile k (S z))+64<=lin3xs6_z_v23_chain.low10R la lb n hh cb ->
 Plain k 1 (2+z) -> kindOf k 1=Spent -> kidFs k 1 (2+z) fr3=F1 ->
 lin3ya4_three1.RowsE la lb 0 n z hh cb mg3 fr3 F1 (lin3v22_cap.yhiOf n z) (kidVs k 1 (2+z)).
Proof.
 intros k Kz Z1 B LF G N3 Fo. assert (K:7<=k) by lia.
 assert (F1s:Fact k 1 Spent) by (rewrite <-N3;pose proof (proj1 (G 1 ltac:(lia))) as Q;clear -Q;unfold Good in Q;tauto).
 pose proof (cap_spent n z Kz F1s) as Ca. pose proof (rear_spent k z K Kz F1s) as RR.
 pose proof (lin3ya4_three0b.rear_limit n z Kz Ca) as RL. cbv zeta in RL. fold k in RL.
 unfold lin3ya4_three1.RowsE. cbv zeta. fold k. assert (E0:k-7-z=0) by lia. rewrite E0,Nat.add_0_r.
 set (lo:=lin3xs6_z_v23_chain.low10R la lb n hh cb) in *. set (D:=dP (lin3e584_row.profile k (S z))) in *.
 set (hi3:=limit (upperP k)+upperP k+2+finalCall (lin3e671_law.rootDate k)/2+S (finalCall (lin3e671_law.rootDate k)-horizonX k)*(Pnx (upperP k)+3)+horizonX k/2+3*Pnx (upperP k)+10) in *.
 assert (DT:128<=D) by (destruct (origin_basic k z K ltac:(lia)) as (_ & _ & L & _);exact L).
 assert (ZD:8*z+8<=D).
 { destruct (lin3v05_band.top_facts k z Kz) as (_ & HTz & _ & _ & Hzz & _). cbv zeta in HTz. fold D in HTz. clear -HTz Hzz. lia. }
 assert (P3D:Pnx (PL k 3)<=D).
 { unfold D. rewrite lin3e684_depth.price_at. change (Pnx (PL k 3)) with (PL k 4). replace (4+S z) with (S z+4) by lia. rewrite <-lin3f63_eight.lift_PL. apply le_liftP. }
 pose proof (lin3f27_link.limit_mono (PL k 3) D ltac:(unfold Pnx in P3D;lia)) as LM3.
 set (ws:=kidVs k 1 (2+z)). assert (LW:length ws=2+z) by (unfold ws,kidVs;rewrite List.length_map,List.length_seq;reflexivity).
 assert (Fs:Facts k 1 (rowsK k 1 (2+z))) by (apply facts_K;intros i I1;exact (proj1 (G i I1))).
 assert (GR:rowsGrow ws<=rowsGrow (rearRows k z)).
 { rewrite RR. change ws with (rowV k 1 false (kindOf k 1)::kidVs k 2 (S z)). rewrite N3,(grow_cons _ (kidVs k 2 (S z))),(grow_cons _ (List.map (lin3xu0_level.oldV k) (List.seq 2 (S z)))). apply Nat.add_le_mono_l. rewrite <-(vs_is k (S z) 2 (fun i I1=>proj2 (G i ltac:(lia)))).
   pose proof (lin3xu0_level.rowsV_grow k (rowsK k 2 (S z)) K 2 false (facts_K k (S z) 2 (fun i I1=>proj1 (G i ltac:(lia))))) as Gr. rewrite rowsK_len,(costs_none k _ 2 (none_of k (S z) 2 (fun i I1=>proj2 (G i ltac:(lia))))),Nat.add_0_r in Gr. exact Gr. }
 assert (RL2:hi3+rowsGrow (rearRows k z)+3*D+Pnx D+40<=limit (PL k 3)) by (clear -RL;lia).
 assert (E3:dP (rD k 1)=PL k 3) by reflexivity.
 split;[exact Ca|]. split;[apply Nat.le_0_l|]. rewrite !Nat.sub_0_r,Nat.add_0_r. split.
 { rewrite <-Fo. change (Pnx (Pnx (upperP k))) with (dP (rD k 1)). apply (kid_links k K);[lia|exact G|lia|clear -LF;lia| |].
   - rewrite E3,lin3f63_eight.lift_PL. replace (2+z+3) with (4+S z) by lia. rewrite <-lin3e684_depth.price_at. fold D. clear -LF ZD B. lia.
   - fold ws. rewrite E3. clear -RL2 GR. lia. }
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
   + fold D. clear -GR RL2 LM3. lia.
   + fold D. pose proof (lin3f27_link.limit_mono D (Pnx D) ltac:(unfold Pnx;lia)) as LM. clear -GR RL2 LM3 LM. lia.
   + unfold lin3v22_cap.yhiOf. cbv zeta. fold k. rewrite E0,Nat.add_0_r. fold D hi3. clear -GR. lia.
Qed.

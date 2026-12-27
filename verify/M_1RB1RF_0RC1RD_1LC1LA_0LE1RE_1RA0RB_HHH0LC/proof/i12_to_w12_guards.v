(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_e25_far2 e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie
 e229_to_e302_slope e232_to_e493_land e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget e289_to_f80_f31_ten e30_to_e40_chk e318_to_e675_turn
 e343_to_e695_law e38_to_e579_speed e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core e445_to_i49_final e448_to_f23_slots e450_to_xi2_site
 e477_to_f03_head e491_to_e706_join e499_to_e512_hit e522_to_e566_weight e565_to_exv_law e586_to_e762_edge e648_to_x93_return e650_to_xv4_visit
 e652_to_i37_row e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e697_to_h22_four e708_to_x04_series e714_to_x04_gap e725_space_to_space
 e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot e742_to_v05_band e74_to_e196_spill e786_to_v10_fold f14_to_v07_marg f17_to_h93_rows f56_to_xe5_cut
 h68_to_x12_v_i40_rows i02_to_v14_face i03_to_v13_slot i04_to_v06_grow i24_to_v22_second i24_to_x05_three.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation gfront := lin3i42_link.gfront.

Module lin3i12_rows.
Import lin3e565_seed lin3e736_bare lin3e41_tow lin3e42_fast lin3e227_upper lin3e715_saved lin3e38_lvl lin3e20_zone lin3e570_row lin3e659_bound
 lin3e729_caller lin3e716_iter lin3e725_tag lin3e566_law lin3e41_fin lin3e729_ready lin3f58_third lin3f62_scale lin3e735_plain lin3f57_third
 lin3e653_start lin3e565_tail lin3e722_price lin3e570_block lin3e566_core lin3e566_stream.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps rearAfter lin3e93_sweep.p4
 lin3e111_marg.BQ horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker
 lin3e573_order.valueAt rowPrice tollL rowFund returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg
 lin3e653_find.limitAt lin3e653_site.fourthAge.
Theorem none_bottom d r j :
 let P:=dP d in
 RegA P -> P mod 4=0 -> (2<=dlam d)%Z ->
 (forall i,1<=i<thirdDate j -> earlyPrice P (rowPrice d r i)) ->
 returnFields d r (thirdDate j)=(thirdDate j/2,rowGap d r j,None,None) /\ taggedGap (Pnx P) (rowGap d r j).
Proof.
 intros P R D Lm Pay. split;[exact (lin3i09_fee.fields_none d r j)|].
 rewrite <-(kept_gap d r j Lm).
 apply (lin3e736_bare.gap_reserve d r (localDate j) R D).
 intros i I. apply Pay. unfold localDate,thirdDate in *. lia.
Qed.
End lin3i12_rows.

Module lin3i49_form.
Import lin3e257_measured lin3e669_origin lin3e723_intro lin3e724_save lin3e724_tok lin3e566_core lin3e565_seed lin3e41_tow lin3e42_fast lin3e257_div
 lin3e39_inst lin3e227_upper lin3e35_kap lin3f10_guard lin3e504_hist lin3e714_train lin3e38_lvl lin3e257_budget lin3e20_zone lin3e584_row lin3e570_row
 lin3f27_link lin3e659_bound lin3e729_caller lin3e716_iter lin3e725_tag lin3e663_rate lin3f59_rows lin3e735_plain lin3f27_fold lin3e653_find
 lin3e565_tail lin3e729_ready lin3e763_facts lin3e570_slots lin3e570_block lin3e722_price.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGap := lin3e566_stream.rowGap.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps rearAfter lin3e93_sweep.p4
 lin3e111_marg.BQ lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker
 lin3e573_order.valueAt rowPrice tollL rowFund returnFields rowGrow midLow rowFront botMg limitAt lin3e653_site.fourthAge.
Lemma retreat_two i : 2<=retreat i.
Proof. destruct i as [|j];cbn [retreat];[lia|]. pose proof (Nat.pow_nonzero 4 j ltac:(lia)). lia. Qed.
Lemma guard_form mg d r u m (v:lin3e257_budget.fields) (fr:lin3f27_link.front) lo hi :
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> u<m ->
 lin3h97_row.rowOK d r u -> lin3h97_scan.guardsW d r u (u/2) (m-u) ->
 pricesFit d r m (savedCount d r u (u/2) (m-u)) -> 0<savedCount d r u (u/2) (m-u) ->
 lin3i42_link.botOKG (dP d) (FE,3) v ->
 Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+lin3f27_link.rowGrow d r u m+3<=lin3e714_train.limit (dP d) ->
 lin3i42_link.rowGuardG mg d r u m v (fr,3) lo hi /\
 lin3i42_link.rowFrontG d r u m v (fr,3)=lin3i42_link.botG (FE,3) v.
Proof.
 intros R0 R1 J Ok Gd Pf Pos Bg Lo Hi. split.
 - unfold lin3i42_link.rowGuardG. cbv zeta.
   split;[exact R0|]. split;[exact R1|]. split;[exact (proj1 Ok)|]. split;[intros _;exact Ok|].
   split;[exact Gd|]. split;[exact Pf|].
   destruct (savedCount d r u (u/2) (m-u)) as [|c] eqn:Ec;[exfalso;lia|].
   split;[unfold lin3i42_link.gapsOKG;cbn [fst snd];destruct fr;auto|].
   split;[intros _;destruct fr;cbn;split;try reflexivity;discriminate|].
   split;[|exact (conj Lo Hi)].
   replace (m-u) with (S (m-1-u)) by lia. exact Bg.
 - unfold lin3i42_link.rowFrontG. replace (m-u) with (S (m-1-u)) by lia. reflexivity.
Qed.
Lemma lift_le n : forall P, P<=lin3f27_fold.liftP n P.
Proof.
 induction n as [|n IH];intro P;cbn [lin3f27_fold.liftP];[lia|]. specialize (IH (Pnx P)). unfold Pnx in *. lia.
Qed.
Lemma limit_mono P Q : P<=Q -> lin3e714_train.limit P<=lin3e714_train.limit Q.
Proof. intro H. unfold lin3e714_train.limit. apply Nat.pow_le_mono_l. lia. Qed.
Local Transparent returnFields.
Lemma ret_cut d r j a : a<4 -> returnFields d r (thirdDate j+a)=lin3i38_kept.cutFields d r j a.
Proof.
 intro A. rewrite (lin3i09_fee.fields_at d r j a A).
 destruct a as [|[|[|[|a]]]];try reflexivity. exfalso. lia.
Qed.
Local Opaque returnFields.
Section Slots.
Variables (d:ldat) (r:Z) (j:nat).
Hypothesis R : RegA (dP d).
Hypothesis D4 : dP d mod 4=0.
Hypothesis L : (2<=dlam d)%Z.
Lemma token_row : (forall i,1<=i<thirdDate j -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3h101_row.tokenGap (dP d) (rowGap d r j).
Proof.
 intro Pay. rewrite <-(lin3e570_block.kept_gap d r j L).
 unfold lin3e570_slots.keptAt,lin3e570_slots.feeAt,lin3e565_pass.returnGap,lin3e566_core.localDate.
 set (b:=rowPrice d r (S (5+4*j))). set (c:=rowPrice d r (S (S (5+4*j)))). set (x:=rowPrice d r (5+4*j+3)).
 exists (lin3e257_div.token (dP d) x (lin3e271_full.train_cost (dP d) b c)-2)%Z.
 split.
 - apply (lin3e724_tok.returned_band (dP d) b c x R D4);apply Pay;unfold thirdDate;lia.
 - rewrite Z2N.inj_sub by lia. reflexivity.
Qed.
Lemma word_any G a b : lin3h101_row.tokenGap (dP d) G -> earlyPrice (dP d) a -> earlyPrice (dP d) b ->
 lin3e723_intro.priceB (dP d) (lin3e288_reserve.save (dP d) G a b) /\
 lin3e723_intro.residueB (dP d) (lin3e288_reserve.save (dP d) G a b)=3.
Proof. intros (z & Rz & ->) Ea Eb. exact (lin3e724_save.saved_price (dP d) a b z R D4 Ea Eb Rz). Qed.
Theorem slot_none : (forall i,1<=i<thirdDate j -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3i42_link.botOKG (dP d) (FE,3) (returnFields d r (thirdDate j)) /\
 lin3i42_link.botG (FE,3) (returnFields d r (thirdDate j))=(FE,3).
Proof.
 intro Pay. destruct (lin3i12_rows.none_bottom d r j R D4 L Pay) as [F T]. rewrite F.
 split;[exact (conj T I)|reflexivity].
Qed.
Theorem slot_fee u : u=S (thirdDate (thirdLength u)) -> (forall i,1<=i<u -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3i42_link.botOKG (dP d) (FE,3) (returnFields d r u) /\
 lin3i42_link.botG (FE,3) (returnFields d r u)=(FV,3).
Proof.
 intros Y Pay. destruct (lin3i12_fee.fee_alone d r u R D4 L Y Pay) as (n & y & F & B & Rn & _). rewrite F. split.
 - split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|exact B].
 - cbn [lin3i42_link.botG fst snd]. rewrite Rn. reflexivity.
Qed.
Theorem slot_word : (forall i,1<=i<thirdDate j+2 -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3i42_link.botOKG (dP d) (FE,3) (returnFields d r (thirdDate j+2)) /\
 lin3i42_link.botG (FE,3) (returnFields d r (thirdDate j+2))=(F1,3).
Proof.
 intro Pay. rewrite (ret_cut d r j 2 ltac:(lia)),(lin3i41_prices.fields_word d r j L).
 assert (Tk:lin3h101_row.tokenGap (dP d) (rowGap d r j)) by (apply token_row;intros i I;apply Pay;lia).
 assert (Ea:earlyPrice (dP d) (rowPrice d r (thirdDate j))) by (apply Pay;unfold thirdDate;lia).
 assert (Eb:earlyPrice (dP d) (rowPrice d r (S (thirdDate j)))) by (apply Pay;unfold thirdDate;lia).
 destruct (word_any _ _ _ Tk Ea Eb) as (Wp & Wr).
 split;[|reflexivity]. split;[reflexivity|]. split;[exact D4|].
 split;[exact (lin3e735_fee.middle_price (dP d) _ R D4 Eb)|].
 split;[exact Wp|]. split;[exact (proj1 (proj2 R))|exact Wr].
Qed.
Theorem slot_pair : (forall i,1<=i<thirdDate j+3 -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3i42_link.botOKG (dP d) (FE,3) (returnFields d r (thirdDate j+3)) /\
 lin3i42_link.botG (FE,3) (returnFields d r (thirdDate j+3))=(F1,3).
Proof.
 intro Pay. rewrite (ret_cut d r j 3 ltac:(lia)),(lin3i43_slots.fields_pair d r j L).
 assert (Tk:lin3h101_row.tokenGap (dP d) (rowGap d r j)) by (apply token_row;intros i I;apply Pay;lia).
 assert (Ea:earlyPrice (dP d) (rowPrice d r (thirdDate j))) by (apply Pay;unfold thirdDate;lia).
 assert (Eb:earlyPrice (dP d) (rowPrice d r (S (thirdDate j)))) by (apply Pay;unfold thirdDate;lia).
 assert (Ec:earlyPrice (dP d) (rowPrice d r (S (S (thirdDate j))))) by (apply Pay;unfold thirdDate;lia).
 destruct (word_any _ _ _ Tk Ea Eb) as (Wp & Wr).
 split;[|reflexivity]. split;[reflexivity|]. split;[reflexivity|].
 split;[exact (lin3e722_place.good_fee (dP d) _ _ R D4 Eb Ec)|].
 split;[exact Wp|]. split;[exact (proj1 (proj2 R))|exact Wr].
Qed.
End Slots.
Section RootPlus.
Variable k : nat.
Hypothesis K : 6<=k.
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Lemma plain_root : plainRow d r.
Proof.
 destruct (lin3e669_origin.bottom_ready k K) as [V A].
 split;[exact V|]. split.
 - change (dP (lowD k 3)) with (Pnx (PK k)). apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold Pnx. lia.
 - intro x. change (dlam (lowD k 3)) with (lamT 0). change (dkap (lowD k 3)) with (kapT k 0).
   exact (lin3e735_plain.tier_residue k 0 K x).
Qed.
End RootPlus.
End lin3i49_form.

Module lin3w07_pair.
Import lin3e565_seed lin3e722_price lin3e734_room lin3e41_tow lin3e42_fast lin3e221_loop lin3b2_rle lin3e525_tick lin3e671_law lin3e223_place
 lin3e35_kap lin3f10_guard lin3e714_train lin3e38_lvl lin3e437_six lin3e554_source lin3e668_law lin3f17_row lin3e727_after lin3e728_guard lin3f26_base
 lin3e729_slots lin3e20_zone lin3e570_row lin3e695_drop lin3f26_generic lin3e729_caller lin3e716_iter lin3e40_w4 lin3e653_start lin3e565_tail
 lin3f71_body lin3e725_tag lin3f27_link lin3e695_line lin3e726_lean lin3e726_paid lin3f26_older.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate P0K
 lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt rowPrice lin3e227_upper.tollL rowFund returnFields rowGrow midLow rowFront
 botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Definition bodyGuardP mg d r u t (y g:N) lo hi :=
 let P:=dP d in let h:=u/2 in
 rOK mg /\ rOK (mg+2) /\ 128<=P /\ linedUp d /\ paidOK d r u /\ midOK d r u /\ leanOK d r u /\
 row_guards d r u h t /\ savedCount d r u h t<=h /\
 lin3h97_link.pairOK P y g /\
 64<=lo /\ Z.to_nat (mg-536870912)+(Pnx P+36)<=lo+t*(P+3) /\ hi+t*(P+3)+h+3*P+14<=limit P.
Theorem body_link_pair mg d r u a nn y g f lo hi q s :
 let P:=dP d in let t:=S a in
 bodyGuardP mg d r u t y g lo hi -> lo<=q<=hi -> lin3f17_row.rowAt mg P f q 3 s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+2) (Pnx P) lin3f27_link.F1 q' e /\
  q+t*(P+3)<=q'<=q+t*(P+3)+u/2+3*P+10 /\
  forall T,den (rearAfter d r u (u/2) t (slotRuns P (nn,sixGap P,Some y,Some g) T)) 0inf=obj (den T 0inf).
Proof.
 intros P t G Q H. unfold bodyGuardP in G. cbv zeta in G. fold P in G.
 destruct G as (R0 & R2 & L & Ln & Hp & Hm & He & Gd & Sv & Bg & Lo & Mid & Hi).
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct (lin3f80_f26_generic.row_rewind_c d r u L Ln Hp Hm He mg u (u/2) t R1 (le_n u) Gd f q s ltac:(lia)
   ltac:(fold P;destruct f;lia) H) as (o2 & l2 & e2 & y0 & Run2 & M2 & Sz & D2).
 fold P in Sz. unfold t in Sz at 3. cbv iota in Sz. unfold t in M2. cbv iota in M2.
 destruct (lin3i24_link.pair_plain mg P y g y0 e2 R0 L Bg ltac:(destruct f;lia) ltac:(destruct f;lia) M2)
   as (o & l & e & Run & M & D).
 do 3 eexists. exists (y0+3*P+7).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run)|].
 split.
 - refine (lin3i06_rear.margin_mono (mg+1) (mg+2) _ _ _ _ _ _ _ (lin3f27_link.p4_nonneg _) M).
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
 pose proof (plain_second k (PeanoNat.Nat.lt_le_incl _ _ K)) as Pl. fold d r2 in Pl.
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
 split;[exact (second_lined k (PeanoNat.Nat.lt_le_incl _ _ K))|].
 split. { intros v y h0 P0 x0 V. exact (second_paid_end k v y K V). }
 split. { intros v y p h0 P0 x0 V. exact (second_lean_middle k v y p K V). }
 split. { intros v y h0 P0 x0 D0 g V. exact (second_lean_end k v y K V). }
 split;[exact Gd|]. split;[exact (second_saved_le k x (x/2) T Gd)|].
 split;[exact W|lia].
Qed.
Definition secondEnds0 n : Prop :=
 let k:=level n in let C:=lin3e671_law.rootDate k in let m:=finalCall C in let x:=horizonX k in
 5<=S (m-x) /\ lin3e728_guard.endsFit k C.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
End lin3w07_pair.

Module lin3w07_rows.
Import lin3e565_seed lin3e570_block lin3e722_price lin3e41_tow lin3e42_fast lin3e227_upper lin3f10_guard lin3e714_train lin3e38_lvl lin3e20_zone
 lin3f56_shape lin3e570_row lin3e695_drop lin3f26_generic lin3e659_bound lin3e729_caller lin3f56_rear lin3f56_lean lin3e716_iter lin3e566_law
 lin3e41_fin lin3f58_keep lin3f58_third lin3f62_scale lin3f34_rows lin3e735_plain lin3e695_line lin3f57_third lin3f57_rear lin3e653_start
 lin3e565_tail lin3e735_read lin3e725_tag lin3f63_eight lin3f27_link.
Local Notation FV := lin3f27_link.FV.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps rearAfter lin3e93_sweep.p4
 lin3e111_marg.BQ horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker
 lin3e573_order.valueAt rowPrice tollL rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Lemma pair_slot_returned d r u :
 let P:=dP d in
 RegA P -> lin3e725_tag.plainRow d r -> (4*dM d<=4^Z.of_nat P)%Z -> 9<=u -> u mod 4=0 ->
 (forall i,i<u -> rowFund d r i) ->
 lin3w07_rowp.pairSlot P (returnFields d r u).
Proof.
 intros P R A M U9 U4 Fund.
 pose proof (proj1 (proj2 A)) as D. fold P in D.
 pose proof (proj1 (proj2 (proj1 (proj1 A)))) as Lm.
 set (j:=thirdLength u).
 assert (Y:u=thirdDate j+3).
 { unfold j,thirdLength,thirdDate. pose proof (Nat.div_mod (u-9) 4 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)). pose proof (Nat.div_mod u 4 ltac:(lia)).
   revert H H0 H1. rewrite U4. generalize ((u-9)/4),((u-9) mod 4),(u/4). intros. lia. }
 assert (Pay:forall i,1<=i<thirdDate j+3 -> earlyPrice P (rowPrice d r i)).
 { intros i I. destruct (lin3e570_block.price_bounds _ _ _ (Fund i ltac:(lia))) as [L0 U0].
   split;[exact L0|]. split;[lia|].
   exact (lin3e725_tag.plain_digit d r i (i/2) A ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia)). }
 destruct (lin3i49_form.slot_pair d r j R D Lm Pay) as [OK _].
 pose proof (lin3i49_form.ret_cut d r j 3 ltac:(lia)) as E.
 rewrite (lin3i43_slots.fields_pair d r j Lm),<-Y in E.
 rewrite <-Y,E in OK. destruct OK as (_ & _ & W).
 unfold lin3w07_rowp.pairSlot. do 3 eexists. split;[exact E|exact W].
Qed.
Theorem pair_cut_guard mg d r u m fr lo hi :
 let P:=dP d in
 rOK mg -> rOK (mg+2) -> RegA P -> lin3e725_tag.plainRow d r -> (4*dM d<=4^Z.of_nat P)%Z -> linedUp d ->
 9<=u -> u<m -> (forall i,i<u -> rowFund d r i) -> u mod 4=0 ->
 paidOK d r u -> midOK d r u -> leanOK d r u -> row_guards d r u (u/2) (m-u) ->
 afterGaps fr (wideMarker d r (m-1))<>FV ->
 64<=lo -> Z.to_nat (mg-536870912)+(Pnx P+37)<=lo+midLow d r u m -> hi+rowGrow d r u m+3<=limit P ->
 lin3w07_rowp.rowGuardP mg d r u m (returnFields d r u) fr lo hi.
Proof.
 intros P R0 R2 R A M Ln U9 Um Fund Nz Hp Hm He Gd Fr Lo Mid Hi.
 pose proof (proj1 (proj1 R)) as L976.
 pose proof (pair_slot_returned d r u R A M U9 Nz Fund) as PS. fold P in PS.
 unfold lin3w07_rowp.rowGuardP. cbv zeta.
 destruct (m-u) as [|a] eqn:Et;[lia|]. cbn [savedCount midFront].
 replace (u+a) with (m-1) by lia.
 split;[exact R0|]. split;[exact R2|]. split;[fold P;lia|]. split;[exact Ln|]. split;[lia|].
 split;[exact Hp|]. split;[exact Hm|]. split;[exact He|]. split;[exact Gd|].
 split. { pose proof (lin3e725_tag.emitted_tags d r (m-1) A) as E. replace (S (m-1)) with m in E by lia. exact E. }
 split;[exact Fr|]. split;[exact PS|exact (conj Lo (conj Mid Hi))].
Qed.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
End lin3w07_rows.

Module lin3i17_zone.
Import Individual62 lin3e41_tow lin3e729_caller lin3e653_find lin3e725_tag lin3e584_row lin3e584_plan.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e27_geo.lam2.
Lemma cut_gaps d r u m v :
 lin3f59_rows.basicRow (d,r,u,m,v) -> 0<u -> pricesFit d r u (u/2).
Proof.
 intros (_ & R & Pl & M & _ & F) U.
 exact (lin3e735_train.original_prices d r u Pl U (lin3e735_read.marker_room d R M) (F (u-1) ltac:(lia))).
Qed.
Local Opaque returnFields.
End lin3i17_zone.

Module lin3w03_size.
Import lin3e257_measured lin3e41_tow lin3e221_loop lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place lin3e716_iter.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps
 lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Lemma mul_lin a b c u F X : a*u<=b*F+c -> a*(u*X)<=b*(F*X)+c*X.
Proof. intro H. pose proof (Nat.mul_le_mono_r _ _ X H) as M. nia. Qed.
Lemma grow_rows n z :
 level n=z+7 -> let k:=level n in
 lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)<=8*dP (profile k (S z)).
Proof.
 intros K k. pose proof (lin3v06_grow.coarse_all n z K) as (_ & _ & _ & _ & G). cbv zeta in G. fold k in G.
 unfold lin3i48_shape.rootRow in G. cbn [lin3f27_fold.rowsGrow] in G. unfold lin3f27_link.rowGrow in G.
 revert G. generalize (lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)),(dP (profile k (S z))).
 intros g T. generalize ((S (S (lastTurn k))-rootDate k)*(dP (lowD k 3)+3)). intros. lia.
Qed.
Lemma cut_gen mg d r u m v (fr:lin3f27_link.front) (f':gfront) :
 u<m -> lin3i42_link.botOKG (dP d) (lin3f27_link.FE,3) v -> lin3i42_link.botG (lin3f27_link.FE,3) v=f' ->
 (forall lo hi,Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+lin3f27_link.rowGrow d r u m+3<=lin3e714_train.limit (dP d) ->
   lin3i42_link.rowGuardG mg d r u m v (fr,3) lo hi) ->
 (forall lo hi,Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+lin3f27_link.rowGrow d r u m+4<=lin3e714_train.limit (dP d) ->
   lin3v11_tierows.rowGuardG2 mg d r u m v (fr,3) lo hi) /\
 lin3v11_tierows.rowFrontG2 d r u m v (fr,3)=f'.
Proof.
 intros J Bg Fb G. split.
 - intros lo hi Lo Hi. exact (proj1 (lin3v11_tierows.guard_2 _ _ _ _ _ _ _ _ _ (G lo hi Lo ltac:(lia)))).
 - unfold lin3v11_tierows.rowFrontG2. replace (m-u) with (S (m-1-u)) by lia. cbn [lin3i42_link.midG].
   rewrite (lin3v11_tie.botG_2 _ _ _ Bg). exact Fb.
Qed.
Lemma tie_grow d r u : u+3*dP d+10<=lin3f27_link.rowGrow d r u u+1.
Proof.
 unfold lin3f27_link.rowGrow. rewrite Nat.sub_diag. change (lin3e716_iter.savedCount d r u (u/2) 0) with (u/2).
 pose proof (Nat.div_mod_eq u 2). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)). lia.
Qed.
Lemma tie_gen mg d r u m v0 (f g f':gfront) :
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> 128<=dP d -> lin3f59_rows.basicRow (d,r,u,m,v0) -> 0<u ->
 lin3i42_link.gapsOKG f (u/2) -> lin3i42_link.gapsG f (u/2)=g ->
 forall v,lin3i42_link.botOKG (dP d) g v -> lin3i42_link.botG g v=f' ->
 (forall lo hi,Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+lin3f27_link.rowGrow d r u u+4<=lin3e714_train.limit (dP d) ->
   lin3v11_tierows.rowGuardG2 mg d r u u v f lo hi) /\
 lin3v11_tierows.rowFrontG2 d r u u v f=f'.
Proof.
 intros R0 R1 L B U Gk Eg v Bg Fb. split.
 - intros lo hi Lo Hi. apply lin3v11_tierows.guard_tie2;try assumption.
   + exact (lin3i17_zone.cut_gaps d r u m v0 B U).
   + rewrite Eg. exact (lin3v11_tie.botOK_2 _ _ _ Bg).
   + pose proof (tie_grow d r u). lia.
 - unfold lin3v11_tierows.rowFrontG2. rewrite Nat.sub_diag.
   change (lin3e716_iter.savedCount d r u (u/2) 0) with (u/2). cbn [lin3i42_link.midG].
   rewrite Eg. rewrite (lin3v11_tie.botG_2 _ _ _ Bg). exact Fb.
Qed.
Lemma limit_up k z : k=z+7 -> 48*dP (profile k (S z))<=lin3e714_train.limit (upperP k).
Proof. intro K. exact (lin3v05_step.limit_top k z K). Qed.
Lemma root_floor k z : Pnx (upperP k)<=dP (profile k (S z)).
Proof. rewrite <-(lin3i48_shape.scale_top k z). exact (lin3i49_form.lift_le (3+z) (Pnx (upperP k))). Qed.
End lin3w03_size.

Module lin3w12_rowg.
Import lin3e565_seed lin3e41_tow lin3e42_fast lin3e227_upper lin3e671_law lin3f10_guard lin3e714_train lin3e38_lvl lin3e437_six lin3e554_source
 lin3e668_law lin3f26_base lin3e20_zone lin3e584_row lin3e570_row lin3f27_link lin3e659_bound lin3e729_caller lin3e716_iter lin3e725_tag lin3e41_fin
 lin3e40_w4 lin3f59_rows lin3e735_plain lin3e653_site lin3e653_find lin3e653_start lin3e565_tail lin3e566_law lin3e641_begin lin3e722_price.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate
 lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund returnFields rowGrow midLow rowFront botMg limitAt
 fourthAge.
Definition frontOf (s:nat) : lin3f27_link.front := match s with 0=>FE | 1=>FV | _=>F1 end.
Lemma slot_any d r j s u : RegA (dP d) -> dP d mod 4=0 -> (2<=dlam d)%Z -> s<=3 -> u=thirdDate j+s ->
 (forall i,1<=i<u -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3i42_link.botOKG (dP d) (FE,3) (returnFields d r u) /\
 lin3i42_link.botG (FE,3) (returnFields d r u)=(frontOf s,3).
Proof.
 intros R D4 L S -> Pay. destruct s as [|[|[|[|s]]]].
 - rewrite Nat.add_0_r in *. exact (lin3i49_form.slot_none d r j R D4 L Pay).
 - refine (lin3i49_form.slot_fee d r R D4 L (thirdDate j+1) _ Pay).
   rewrite (lin3w01_ties.len_of _ j 1) by (unfold thirdDate;lia). lia.
 - exact (lin3i49_form.slot_word d r j R D4 L Pay).
 - exact (lin3i49_form.slot_pair d r j R D4 L Pay).
 - exfalso. lia.
Qed.
End lin3w12_rowg.

Module lin3w12_guards.
Import lin3e257_measured lin3e259_index lin3e720_land lin3e565_seed lin3e41_tow lin3e221_loop lin3e227_upper lin3e671_law lin3e223_place
 lin3e699_guard lin3f10_guard lin3e504_hist lin3e714_train lin3e20_zone lin3e584_row lin3e695_law lin3e570_row lin3f27_link lin3e659_bound
 lin3e729_caller lin3e716_iter lin3f59_rows lin3e765_back lin3f27_fold lin3e653_find lin3e565_tail.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowD := lin3f27_fold.rowD.
Local Notation rOK := lin3f10_guard.rOK.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured
 lin3e712_rest.previousGaps lin3e786_fields.rootBottom rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ lin3e653_start.horizonX lin3e653_start.horizonY
 lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund returnFields rowGrow
 midLow rowFront botMg limitAt lin3e653_site.fourthAge.
Definition freeAt (mg:Z) (w:rowD) (f f':gfront) : Prop := let '(d,r,u,m,v):=w in
 (forall lo hi,Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+lin3f27_link.rowGrow d r u m+4<=lin3e714_train.limit (dP d) ->
   lin3v11_tierows.rowGuardG2 mg d r u m v f lo hi) /\
 lin3v11_tierows.rowFrontG2 d r u m v f=f'.
Lemma tie_gen2 mg d r u m v0 (f g f':gfront) v :
 rOK mg -> rOK (mg+1) -> 128<=dP d -> lin3f59_rows.basicRow (d,r,u,m,v0) -> 0<u ->
 lin3i42_link.gapsOKG f (u/2) -> lin3i42_link.gapsG f (u/2)=g ->
 lin3v11_tie.botOKG2 (dP d) g v -> lin3v11_tie.botG2 g v=f' ->
 (forall lo hi,Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+lin3f27_link.rowGrow d r u u+4<=lin3e714_train.limit (dP d) ->
   lin3v11_tierows.rowGuardG2 mg d r u u v f lo hi) /\
 lin3v11_tierows.rowFrontG2 d r u u v f=f'.
Proof.
 intros R0 R1 L B U Gk Eg Bg Fb. split.
 - intros lo hi Lo Hi. apply lin3v11_tierows.guard_tie2;try assumption.
   + exact (lin3i17_zone.cut_gaps d r u m v0 B U).
   + rewrite Eg. exact Bg.
   + pose proof (lin3w03_size.tie_grow d r u). lia.
 - unfold lin3v11_tierows.rowFrontG2. rewrite Nat.sub_diag.
   change (lin3e716_iter.savedCount d r u (u/2) 0) with (u/2). cbn [lin3i42_link.midG]. rewrite Eg. exact Fb.
Qed.
Definition backF1 (s:nat) : lin3f27_link.front := match s with 0=>F1 | 1=>FE | 2=>FV | _=>F1 end.
End lin3w12_guards.

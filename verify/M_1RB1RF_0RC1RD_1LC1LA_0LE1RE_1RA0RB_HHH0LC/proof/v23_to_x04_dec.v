(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import d31_to_e16_pi e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper
 e202_to_i05_turn e20_to_ex5_tie e246_to_i25_sizes e259_to_i38_budget e27_to_e28_merge e27_to_e38_up e289_to_f80_f31_ten e343_to_e695_law
 e39_to_w08_pow e437_to_e566_core e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e522_to_e566_weight
 e547_to_h17_limit e565_to_exv_law e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e687_to_x04_spent e697_to_h22_four e714_to_x04_gap
 e715_to_v19_ctwo e724_to_f80_f23_bottom e725_space_to_space e734_to_x03_tape e736_to_x05_slot e742_to_v05_band e74_to_e196_spill e756_to_i22_rear
 e786_to_v10_fold ex1_to_ya1_cond f17_to_h93_rows f29_to_v23_size f55_to_w32_cstop f56_to_xe5_cut i04_to_v06_grow i47_to_v14_pinchs m1_to_m2_reent
 v14_to_v15_turn v18_to_xf4_cut v19_to_w37_seed.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v23_unpaid.
Import lin3e41_tow lin3e221_loop lin3r_rules lin3e671_law lin3e223_place lin3e35_kap lin3e699_guard lin3f01_site lin3f10_guard lin3e714_train
 lin3e707_token lin3e696_law lin3e437_six lin3e554_source lin3e668_law lin3f16_older lin3e20_zone lin3e756_wide lin3e786_switch lin3e786_test
 lin3e695_law lin3e787_stop lin3f01_guard lin3f03_guard lin3e705_end lin3f18_sweep lin3f55_rows lin3e659_bound lin3e716_iter lin3e664_prefix
 lin3f27_fold lin3e653_start lin3e725_tag lin3f27_link lin3v19_hbot.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow
 wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields midLow rowFront botMg
 lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Lemma low_grow k C :
 let P2:=Pnx (upperP k) in let d:=secondD k in let r2:=initialUpper k in
 let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 7<=k -> x<m -> rowGrow d r2 (S x) (S m)<=m/2+T*(P2+3)+x/2+3*P2+10.
Proof.
 intros P2 d r2 m x T K Xm.
 pose proof (plain_second k (PeanoNat.Nat.lt_le_incl _ _ K)) as Pl. fold d r2 in Pl.
 unfold rowGrow. change (dP d) with P2.
 replace (S m-S x) with (S (m-x-1)) by lia. cbn [savedCount].
 replace (S x+(m-x-1)) with m by lia.
 destruct (usable d r2 m (proj1 Pl)) as (Wm & _).
 assert (Hx:S x/2<=x/2+1).
 { pose proof (Nat.div_mod_eq (S x) 2). pose proof (Nat.div_mod_eq x 2).
   pose proof (Nat.mod_upper_bound (S x) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound x 2 ltac:(lia)). lia. }
 unfold T. replace (S (m-x)) with (S (S (m-x-1))) by lia.
 revert Wm Hx. generalize (wideMarker d r2 m),(S x/2),(m/2),(x/2),(m-x-1). intros. unfold P2,Pnx. nia.
Qed.
End lin3v23_unpaid.

Module lin3x04_lowrow.
Import lin3e318_three lin3e723_intro lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e41_tow lin3m2_ahalf lin3r13_psi lin3e9_unit
 lin3e20_zone lin3e227_upper lin3e671_law lin3e223_place lin3f10_guard lin3e659_bound lin3e716_iter lin3e714_train lin3e653_start lin3e437_six
 lin3e554_source lin3e786_switch lin3e668_law lin3f26_base lin3e111_marg lin3e105_skel lin3f26_generic lin3e93_sweep lin3e725_tag lin3f23_bottom
 lin3e570_block lin3e722_price lin3e566_stream lin3e288_reserve lin3e570_slots lin3e42_fast lin3e27_merge lin3e724_tok lin3e565_pass lin3e34_tr
 lin3e695_line lin3f27_link lin3f31_ten lin3f54_fee lin3f55_rows lin3e767_fund.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured
 lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX
 p4 BQ.
Theorem spent_guard k :
 let d:=lin3e437_six.secondD k in let r:=initialUpper k in let x:=lin3e653_start.horizonX k in
 7<=k -> x mod 4=2 -> lin3e786_switch.secondToll k=false ->
 botGuard2 (dP d) FE (lin3v18_second.spentFields k).
Proof.
 intros d r x K X4 Toll.
 pose proof (plain_second k (PeanoNat.Nat.lt_le_incl _ _ K)) as Pl. fold d r in Pl.
 set (P:=dP d).
 assert (R:RegA P) by exact (regA_PL k 2 ltac:(lia)).
 pose proof (proj1 (proj2 Pl)) as D. fold P in D.
 pose proof (proj1 (proj1 R)) as L976. assert (L128:128<=P) by lia.
 set (j:=thirdLength x).
 assert (X9:9<=x).
 { pose proof (proj1 (proj2 (lin3e550_first.second_before_root k _ ltac:(lia) (lin3e653_start.computed_second k (PeanoNat.Nat.lt_le_incl _ _ K))))) as H. fold x in H. lia. }
 assert (Y:x=S (thirdDate j)).
 { unfold j,thirdLength,thirdDate. pose proof (Nat.div_mod x 4 ltac:(lia)). pose proof (Nat.div_mod (x-9) 4 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(lia)). lia. }
 pose proof (lin3v18_slot.price_nonneg k K) as Y0. fold d r x in Y0.
 assert (Yt:(rowPrice d r x<tollL P)%Z).
 { unfold lin3e786_switch.secondToll in Toll. cbv zeta in Toll. apply Z.leb_gt in Toll. exact Toll. }
 pose proof (lin3x04_spent.toll_eleven P R) as Te.
 assert (Yb:(0<=rowPrice d r x<=11*4^Z.of_nat P)%Z) by lia.
 assert (Ym:(rowPrice d r x mod 4=3)%Z).
 { exact (plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)). }
 assert (Pay:forall i,1<=i<x -> earlyPrice P (rowPrice d r i)).
 { intros i I. exact (lin3f26_base.second_early k i K (proj1 I) (proj2 I)). }
 assert (H4:thirdDate j=localDate j+4) by (unfold thirdDate,localDate;lia).
 pose proof (returned_band P _ _ _ R D (Pay (S (localDate j)) ltac:(clear - H4 Y j x;lia)) (Pay (S (S (localDate j))) ltac:(clear - H4 Y j x;lia)) (Pay (localDate j+3) ltac:(clear - H4 Y j x;lia))) as B.
 assert (W:priceB P (savedAt d r (thirdDate j) (rowGap d r j)) /\ residueB P (savedAt d r (thirdDate j) (rowGap d r j))=3).
 { rewrite <-(kept_gap d r j (lin3e40_w4.lamT_ge 1)).
   unfold savedAt,keptAt,feeAt,returnGap. fold P.
   change 2%N with (Z.to_N 2). rewrite <-Z2N.inj_sub by lia.
   rewrite <-Y. exact (lin3x04_spent.saved_price2 P _ _ _ R D (Pay (thirdDate j) ltac:(lia)) Yb B). }
 destruct W as (Pb & Rb).
 assert (G2:forall q,q<=lin3e714_train.limit (2*P+1) ->
   (BQ q<=Z.of_N (Z.to_N ((128*4^Z.of_nat P+1)*rowPrice d r x+OGc (S P) (KR P) true))<=64*p4 (2*P+4))%Z /\
   rN (Z.to_N ((128*4^Z.of_nat P+1)*rowPrice d r x+OGc (S P) (KR P) true))=1).
 { intros q Q. exact (lin3x04_gap.gap_large2 P (rowPrice d r x) q R D L128 (conj Yb Ym) Q). }
 assert (Eg:Z.to_N (Z.of_N (slotFee d r x)-4-MRof P (rowPrice d r x))=savedAt d r (thirdDate j) (rowGap d r j)).
 { unfold slotFee. cbv zeta. fold j P. unfold savedAt,save. fold P. cbv zeta. rewrite <-Y. unfold MRof. apply f_equal.
   repeat match goal with |- context[Z.of_N ?a] => generalize (Z.of_N a) end.
   repeat match goal with |- context[Z.of_nat (cOv ?a)] => generalize (Z.of_nat (cOv a)) end.
   repeat match goal with |- context[psi ?a ?b] => generalize (psi a b) end.
   generalize (PEc (S P) (KR P) true),(128*4^Z.of_nat P*rowPrice d r x)%Z. clear. intros. lia. }
 unfold lin3v18_second.spentFields. cbv zeta. fold d r x P. rewrite Eg.
 assert (Z0:0<=lin3e714_train.limit (2*P+1)) by lia.
 cbn [botGuard2 lin3f31_ten.botGuard1 botGuard].
 split;[reflexivity|]. split.
 - unfold bigGap. split;[intros q Q;exact (proj1 (proj1 (G2 q Q)))|].
   split;[exact (proj2 (proj1 (G2 0 Z0)))|exact (proj2 (G2 0 Z0))].
 - unfold wordOK. cbv zeta.
   pose proof (fun q Q=>merged_word P _ q R L128 Pb Rb Q) as H. cbv zeta in H.
   destruct (H 0 Z0) as (B1 & _ & N1).
   split;[exact B1|]. split;[|split;[exact (proj2 (proj1 (proj2 (H 0 Z0))))|exact N1]].
   intros q Q. exact (proj1 (proj1 (proj2 (H q Q)))).
Qed.
Lemma guards_first d r u t :
 plainRow d r -> lin3e318_three.rapid d -> pricesFit d r u (u/2) ->
 lin3f57_rear.shortKeep d r u t -> lin3f26_generic.row_guards d r u (u/2) t.
Proof.
 intros A Rp F ([i Li] & Du & Fi & Fo & Mk & Hs) a T. cbv zeta.
 destruct (Hs a T) as [H0 H2]. split;[exact H0|]. split;[exact H2|].
 split;[exact (lin3e716_iter.keep_later d r u (u/2) i (proj1 A) Li Rp Du ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia) Fi Fo Mk a)|].
 destruct a as [|a];cbn [lin3e716_iter.savedCount].
 - rewrite Nat.add_0_r. exact F.
 - replace (u+S a) with (S (u+a)) by lia. exact (emitted_tags d r (u+a) A).
Qed.
Theorem low_row_guard2 k lo hi :
 let C:=lin3e671_law.rootDate k in let P2:=Pnx (upperP k) in
 let d:=lin3e437_six.secondD k in let r:=initialUpper k in let x:=lin3e653_start.horizonX k in let m:=lin3e668_law.finalCall C in
 7<=k -> x mod 4=2 -> lin3e786_switch.secondToll k=false -> x<m ->
 lin3e659_bound.wideMarker d r x=x/2 -> lin3f56_lean.clearOK d r (S x) -> lin3f57_rear.shortKeep d r (S x) (m-x) ->
 64<=lo -> Pnx P2+37<=lo+midLow d r (S x) (S m) -> hi+rowGrow d r (S x) (S m)+3<=lin3e714_train.limit P2 ->
 rowGuard2 21 d r (S x) (S m) (lin3v18_second.spentFields k) F1 lo hi /\
 rowFront d r (S x) (S m) (lin3v18_second.spentFields k) F1=F1.
Proof.
 intros C P2 d r x m K X4 Toll Xm Wx Cl Kp Lo Mid Hi.
 pose proof (plain_second k (PeanoNat.Nat.lt_le_incl _ _ K)) as Pl. fold d r in Pl.
 assert (R:RegA (dP d)) by exact (regA_PL k 2 ltac:(lia)).
 pose proof (proj1 (proj1 R)) as L976.
 assert (Rp:lin3e318_three.rapid d) by exact (lin3e318_three.middle_rapid k _ _ _ ltac:(lia)).
 assert (Half:S x/2=x/2).
 { pose proof (Nat.div_mod x 4 ltac:(clear;lia)). pose proof (Nat.div_mod x 2 ltac:(lia)). pose proof (Nat.div_mod (S x) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound x 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S x) 2 ltac:(lia)). lia. }
 assert (Et:S m-S x=m-x) by lia.
 assert (X3:3<=S x) by (pose proof (Nat.Div0.mod_le x 4);clear -X4 H;lia).
 assert (Ta:exists a,m-x=S a) by (exists (m-x-1);lia). destruct Ta as (a & Ta).
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp X3 Cl) as (Hp & Hm & He).
 assert (F0:pricesFit d r (S x) (S x/2)).
 { rewrite Half,<-Wx. exact (emitted_tags d r x Pl). }
 pose proof (guards_first d r (S x) (m-x) Pl Rp F0 Kp) as Gd.
 pose proof (spent_guard k K X4 Toll) as Bg. cbv zeta in Bg. fold d in Bg.
 split.
 - unfold rowGuard2. cbv zeta. rewrite Et.
   split;[unfold lin3f10_guard.rOK;lia|]. split;[unfold lin3f10_guard.rOK;lia|]. split;[lia|].
   split;[exact (lin3e695_line.second_lined k (PeanoNat.Nat.lt_le_incl _ _ K))|].
   split;[intros _;exact (conj Hp (conj Hm He))|]. split;[exact Gd|].
   split.
   { rewrite Ta. cbn [lin3e716_iter.savedCount]. replace (S x+a) with m by lia. exact (emitted_tags d r m Pl). }
   split;[intros _ E;destruct (lin3e716_iter.savedCount d r (S x) (S x/2) (m-x));discriminate|].
   split;[rewrite Ta;exact Bg|]. split;[exact Lo|]. split;[exact Mid|exact Hi].
 - unfold rowFront. rewrite Et,Ta. reflexivity.
Qed.
End lin3x04_lowrow.

Module lin3x04_dec.
Import lin3e41_tow lin3e221_loop lin3r_rules lin3e671_law lin3e223_place lin3e35_kap lin3e699_guard lin3e714_train lin3e696_law lin3e437_six
 lin3e554_source lin3e668_law lin3e20_zone lin3e756_wide lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f18_sweep
 lin3f55_rows lin3e659_bound lin3f56_lean lin3f57_rear lin3e653_start lin3f71_body lin3f27_link.
Local Notation F1 := lin3f27_link.F1.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K
 lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund
 lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Definition lowDec k : Prop :=
 let d:=secondD k in let r2:=initialUpper k in let x:=horizonX k in let m:=finalCall (lin3e671_law.rootDate k) in
 x mod 4=2 /\ secondToll k=false /\ 4<=m-x /\ wideMarker d r2 x=x/2 /\
 lin3f56_lean.clearOK d r2 (S x) /\ lin3f57_rear.shortKeep d r2 (S x) (m-x).
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP lin3f27_link.midLow.
Theorem low_guard_dec n z :
 let k:=level n in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let x:=horizonX k in let m:=finalCall (lin3e671_law.rootDate k) in
 let v:=lin3v18_second.spentFields k in
 k=z+7 -> lowDec k ->
 lin3f55_rows.rowGuard2 21 d r2 (S x) (S m) v F1 (4*P+45) (limit P+P+2) /\ rowFront d r2 (S x) (S m) v F1=F1.
Proof.
 intros k P d r2 x m v Kz (X4 & Toll & T4 & Wx & Cl & Kp). fold d r2 x m in X4,T4,Wx,Cl,Kp.
 assert (K:7<=k) by lia.
 set (C:=lin3e671_law.rootDate k) in *.
 destruct (lin3v06_coarse.dates_digits n z Kz) as (_ & CH & _). cbv zeta in CH. fold k C in CH.
 destruct (lin3v05_band.top_facts k z Kz) as (HF & _). cbv zeta in HF.
 assert (C12:4*m<=C).
 { unfold m,lin3e668_law.finalCall. pose proof (Nat.div_mod_eq (C-12) 4) as Dv.
   revert Dv. generalize ((C-12)/4),((C-12) mod 4). intros. lia. }
 assert (EP:P=8*P0K k+16) by (unfold P,lin3e223_place.upperP,Pnx,PK;lia).
 assert (MP:m+4<=P) by (clear -C12 CH HF EP;lia).
 assert (Xm:x<m) by lia.
 pose proof (lin3v23_unpaid.low_grow k C K Xm) as LG. cbv zeta in LG. fold d r2 m x P in LG.
 assert (H2:forall a,a/2<=a) by (intro a;apply Nat.Div0.div_le_upper_bound;lia).
 pose proof (H2 x) as X2'. pose proof (H2 m) as M2'.
 destruct (lin3f71_body.body_rooms P (S (m-x)) (x/2) (m/2) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & Hi).
 assert (ML:(m-x)*(Pnx P+3)<=lin3f27_link.midLow d r2 (S x) (S m)).
 { unfold lin3f27_link.midLow. change (dP d) with (Pnx P). replace (S m-S x) with (S (m-x-1)) by lia.
   replace (S (m-x-1)) with (m-x) by lia. lia. }
 pose proof (Nat.mul_le_mono_r 4 (m-x) (Pnx P+3) T4) as M4.
 assert (Lo:Pnx (Pnx P)+37<=4*P+45+lin3f27_link.midLow d r2 (S x) (S m)).
 { revert ML M4. generalize (lin3f27_link.midLow d r2 (S x) (S m)),((m-x)*(Pnx P+3)). clearbody P. clear. unfold Pnx. intros. lia. }
 assert (Hi':limit P+P+2+lin3f27_link.rowGrow d r2 (S x) (S m)+3<=limit (Pnx P)).
 { revert Hi LG. generalize (lin3f27_link.rowGrow d r2 (S x) (S m)),(limit (Pnx P)),(limit P). clearbody P. clear. intros. lia. }
 assert (L64:64<=4*P+45) by (clear -EP;lia).
 exact (lin3x04_lowrow.low_row_guard2 k (4*P+45) (limit P+P+2) K X4 Toll Xm Wx Cl Kp L64 Lo Hi').
Qed.
End lin3x04_dec.

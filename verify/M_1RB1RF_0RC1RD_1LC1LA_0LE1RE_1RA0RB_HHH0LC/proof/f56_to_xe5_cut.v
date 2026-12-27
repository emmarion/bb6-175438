(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import e105_to_e707_train e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie
 e227_to_e335_child e232_to_e493_land e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget e267_to_e581_range e27_to_e38_up e30_to_e40_chk
 e318_to_e675_turn e343_to_e695_law e38_to_e579_speed e39_to_w08_pow e409_to_h50_bridge e445_to_i49_final e491_to_e706_join e516_to_e715_compare
 e51_to_e111_item e565_to_exv_law e585_to_e684_depth e645_to_x17_dig e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put
 e678_to_e716_rear e697_to_e698_second e697_to_h22_four e714_to_x04_gap e725_space_to_space e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot
 e74_to_e196_spill f17_to_h93_rows h32_to_x21_row.
From L3 Require lin3f56_shape.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation APz := lin3e9_unit.AP.

Module lin3f56_rear.
Import lin3e41_tow lin3e42_fast lin3e20_zone lin3f10_guard lin3f27_fold lin3e714_train lin3f55_rows lin3f56_shape lin3e570_row lin3e725_tag
 lin3e695_drop lin3f27_link lin3f26_generic lin3e659_bound lin3e729_caller.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX lin3e93_sweep.p4
 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Definition rowPlain mg (w:rowD) fr lo hi : Prop :=
 let '(d,r,u,m,v):=w in let P:=dP d in
 v=returnFields d r u /\ rOK mg /\ rOK (mg+2) /\ RegA P /\ plainRow d r /\ (4*dM d<=4^Z.of_nat P)%Z /\
 linedUp d /\ 9<=u /\ (forall i,i<u -> rowFund d r i) /\ 64<=lo /\
 ((m=u /\ frontFits (afterGaps fr (u/2)) u /\ Z.to_nat (mg-536870912)+(Pnx P+37)<=lo+u/2 /\
   hi+(u/2+u/2+3*P+10)+3<=lin3e714_train.limit P)
  \/ (u<m /\ u mod 4<>0 /\ paidOK d r u /\ midOK d r u /\ leanOK d r u /\
      row_guards d r u (u/2) (m-u) /\ afterGaps fr (wideMarker d r (m-1))<>FV /\
      Z.to_nat (mg-536870912)+(Pnx P+37)<=lo+midLow d r u m /\ hi+rowGrow d r u m+3<=lin3e714_train.limit P)).
Lemma row_plain mg d r u m v fr lo hi :
 rowPlain mg (d,r,u,m,v) fr lo hi -> rowGuard2 mg d r u m v fr lo hi.
Proof.
 intros (-> & R0 & R2 & R & A & M & Ln & U9 & Fund & Lo & [(-> & Fr & Mid & Hi)|(Um & Nz & Hp & Hm & He & Gd & Fr & Mid & Hi)]).
 - exact (quiet_guard mg d r u fr lo hi R0 R2 R A M Ln U9 Fund Fr Lo Mid Hi).
 - exact (lean_guard mg d r u m fr lo hi R0 R2 R A M Ln U9 Um Fund Nz Hp Hm He Gd Fr Lo Mid Hi).
Qed.
End lin3f56_rear.

Module lin3f57_rear.
Import lin3e41_tow lin3e42_fast lin3e9_unit lin3e20_zone lin3e39_inst lin3f10_guard lin3f27_fold lin3e714_train lin3f56_shape lin3e570_row
 lin3e695_drop lin3f27_link lin3f26_generic lin3e659_bound lin3e729_caller lin3f56_rear lin3f56_lean lin3e716_iter lin3e318_three lin3e735_train
 lin3e735_read lin3e663_drift lin3e665_align lin3e675_zero lin3e695_turn lin3e725_tag.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rearAfter lin3e653_start.horizonX lin3e93_sweep.p4 lin3e111_marg.BQ
 lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Definition shortKeep d r u t :=
 (exists i,dlam d=lamT i) /\ durable d r u /\ fitsRow d r u (u/2) /\ forced d r u /\ markedFrom d r u /\
 forall a,a<t -> 0<wideMarker d r (u+a) /\ wideMarker d r (u+a)+2<=savedCount d r u (u/2) a.
Lemma guards_from_keep d r u t :
 plainRow d r -> rapid d -> (dM d<=AP (dP d))%Z -> 0<u -> rowFund d r (u-1) ->
 shortKeep d r u t -> row_guards d r u (u/2) t.
Proof.
 intros A Rp M U F ([i Li] & Du & Fi & Fo & Mk & Hs) a T. cbv zeta.
 destruct (Hs a T) as [H0 H2]. split;[exact H0|]. split;[exact H2|].
 split;[exact (keep_later d r u (u/2) i (proj1 A) Li Rp Du ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia) Fi Fo Mk a)|].
 destruct a as [|a];cbn [savedCount].
 - rewrite Nat.add_0_r. exact (original_prices d r u A U M F).
 - replace (u+S a) with (S (u+a)) by lia. exact (emitted_tags d r (u+a) A).
Qed.
Definition rowPlain2 mg (w:rowD) fr lo hi : Prop :=
 let '(d,r,u,m,v):=w in let P:=dP d in
 v=returnFields d r u /\ rOK mg /\ rOK (mg+2) /\ RegA P /\ plainRow d r /\ (4*dM d<=4^Z.of_nat P)%Z /\
 linedUp d /\ 9<=u /\ (forall i,i<u -> rowFund d r i) /\ 64<=lo /\
 ((m=u /\ frontFits (afterGaps fr (u/2)) u /\ Z.to_nat (mg-536870912)+(Pnx P+37)<=lo+u/2 /\
   hi+(u/2+u/2+3*P+10)+3<=lin3e714_train.limit P)
  \/ (u<m /\ u mod 4<>0 /\ rapid d /\ clearOK d r u /\ shortKeep d r u (m-u) /\
      afterGaps fr (wideMarker d r (m-1))<>FV /\
      Z.to_nat (mg-536870912)+(Pnx P+37)<=lo+midLow d r u m /\ hi+rowGrow d r u m+3<=lin3e714_train.limit P)).
Lemma row_plain2 mg w fr lo hi : rowPlain2 mg w fr lo hi -> rowPlain mg w fr lo hi.
Proof.
 destruct w as [[[[d r] u] m] v].
 intros (E & R0 & R2 & R & A & M & Ln & U9 & Fund & Lo & [Q|(Um & Nz & Rp & Cl & Kp & Fr & Mid & Hi)]).
 - exact (conj E (conj R0 (conj R2 (conj R (conj A (conj M (conj Ln (conj U9 (conj Fund (conj Lo (or_introl Q))))))))))).
 - destruct (lean_triple d r u A Rp ltac:(lia) Cl) as (Hp & Hm & He).
   pose proof (guards_from_keep d r u (m-u) A Rp (marker_room d R M) ltac:(lia) (Fund (u-1) ltac:(lia)) Kp) as Gd.
   refine (conj E (conj R0 (conj R2 (conj R (conj A (conj M (conj Ln (conj U9 (conj Fund (conj Lo (or_intror _))))))))))).
   exact (conj Um (conj Nz (conj Hp (conj Hm (conj He (conj Gd (conj Fr (conj Mid Hi)))))))).
Qed.
End lin3f57_rear.

Module lin3f58_keep.
Import lin3e565_tail lin3e41_tow lin3e39_inst lin3e227_upper lin3e570_row lin3e659_bound lin3e716_iter lin3e664_prefix lin3f57_rear lin3e566_law
 lin3e41_fin lin3e729_ready lin3e695_edge lin3e663_drift lin3e663_rate lin3e653_start.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps lin3e699_guard.lastTurn
 lin3e671_law.rootDate lin3e137_cnt.cntA rearAfter horizonX lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk
 lin3e93_sweep.vend wideMarker lin3e573_order.valueAt rowPrice tollL.
Lemma markers_from_last d r u t i :
 viable d r -> dlam d=lamT i -> 2<=retreat i -> forced d r u ->
 wideMarker d r u+2<=u/2 -> (0<t -> 0<wideMarker d r (u+t-1)) ->
 forall a,a<t -> 0<wideMarker d r (u+a) /\ wideMarker d r (u+a)+2<=savedCount d r u (u/2) a.
Proof.
 intros V L R F H0 Last a T.
 destruct V as (D & _ & B & _).
 assert (Pos:forall b,b<t -> 0<wideMarker d r (u+b)).
 { intros b Hb. destruct (drift d r u i b D B L F) as [Fb _].
   destruct (drift d r (u+b) i (t-1-b) D B L Fb) as [_ W].
   replace (u+b+(t-1-b)) with (u+t-1) in W by lia. specialize (Last ltac:(lia)). lia. }
 split;[exact (Pos a T)|].
 destruct a as [|a];cbn [savedCount].
 - rewrite Nat.add_0_r. exact H0.
 - destruct (drift d r u i a D B L F) as [Fa _].
   destruct (next_bar d r (u+a) i D B L Fa) as [_ W].
   pose proof (Pos (S a) T) as Q. replace (u+S a) with (S (u+a)) in * by lia. lia.
Qed.
End lin3f58_keep.

Module lin3f63_eight.
Import lin3e41_tow lin3e42_fast lin3e221_loop lin3e227_upper lin3e223_place lin3f10_guard lin3e714_train lin3e38_lvl lin3e20_zone lin3f56_shape
 lin3e570_row lin3f27_link lin3e659_bound lin3e566_law lin3e41_fin lin3e768_choose lin3f58_keep lin3f58_third lin3f62_scale lin3e684_depth
 lin3f34_rows lin3f34_entry lin3e735_plain lin3e695_line lin3f57_third lin3f57_rear lin3f27_fold lin3e653_start lin3e565_tail.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps lin3e716_iter.rearAfter lin3e93_sweep.p4
 lin3e111_marg.BQ horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker
 lin3e573_order.valueAt rowPrice tollL rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt
 lin3e653_site.fourthAge.
Lemma lift_PL k n : forall i,liftP n (PL k i)=PL k (n+i).
Proof.
 induction n as [|a IH];intro i;[reflexivity|]. cbn [liftP]. change (Pnx (PL k i)) with (PL k (S i)).
 rewrite IH. f_equal. lia.
Qed.
End lin3f63_eight.

Module lin3i12_keep.
Import lin3e41_tow lin3e9_unit lin3e227_upper lin3e570_row lin3e659_bound lin3f56_lean lin3e716_iter lin3e318_three lin3e725_tag lin3e695_edge
 lin3e663_rate lin3f58_keep lin3f57_rear.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps rearAfter lin3e93_sweep.p4
 lin3e111_marg.BQ lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA
 Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow
 lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt.
Theorem row_form d r i u m :
 plainRow d r -> rapid d -> clearOK d r u -> 128<=dP d -> 3<=u -> u<m ->
 lin3e729_row.readyRow d r i u m -> 2<=retreat i ->
 (tollL (dP d)<=rowPrice d r u)%Z -> rowFund d r (u-1) ->
 wideMarker d r u+2<=u/2 -> 0<wideMarker d r (m-1) ->
 lin3h97_row.rowOK d r u /\ lin3h97_scan.guardsW d r u (u/2) (m-u) /\
 pricesFit d r m (savedCount d r u (u/2) (m-u)) /\
 savedCount d r u (u/2) (m-u)=wideMarker d r (m-1).
Proof.
 intros A Rp Cl L U3 J Rd R2 Toll Fund H0 Last.
 destruct (Rd J) as (V & Li & _ & Du & Line & Mk).
 destruct (lean_triple d r u A Rp U3 Cl) as (Hp & Hm & He).
 pose proof (proj2 (first_iff d r u V Rp) Toll) as Fi.
 pose proof (forced_fit d r u Rp Fi) as Fo.
 assert (Kp:shortKeep d r u (m-u)).
 { split;[exists i;exact Li|]. split;[exact Du|]. split;[exact Fi|]. split;[exact Fo|]. split;[exact Mk|].
   refine (markers_from_last d r u (m-u) i V Li R2 Fo H0 _).
   intros _. replace (u+(m-u)-1) with (m-1) by lia. exact Last. }
 assert (M:(dM d<=AP (dP d))%Z) by (destruct Rp as (_ & _ & _ & X & _);exact X).
 pose proof (guards_from_keep d r u (m-u) A Rp M ltac:(lia) Fund Kp) as Gd.
 assert (Sv:savedCount d r u (u/2) (m-u)=wideMarker d r (m-1)).
 { destruct (m-u) as [|t] eqn:E;[lia|]. cbn [savedCount]. f_equal. lia. }
 split;[exact (conj L (conj Line (conj Hp (conj Hm He))))|].
 split;[exact (lin3h97_scan.guards_weak d r u (u/2) (m-u) Gd)|].
 split;[|exact Sv]. rewrite Sv.
 pose proof (emitted_tags d r (m-1) A) as T. replace (S (m-1)) with m in T by lia. exact T.
Qed.
End lin3i12_keep.

Module lin3i43_cut.
Import Znumtheory Zpow_facts lin3e27_geo lin3e35_kap lin3e9_unit lin3f10_guard lin3e221_loop lin3e41_tow lin3e20_zone.
Local Open Scope nat_scope.
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation P4 := (Pnx up9).
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation pricesFit := lin3e725_tag.pricesFit.
Local Notation plainRow := lin3e725_tag.plainRow.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation viable := lin3e664_prefix.viable.
Local Notation rapid := lin3e318_three.rapid.
Local Opaque lin3e227_relay.balanceAt lin3e573_order.valueAt.
Lemma mass_at (d:ldat) (r:Z) (u j:nat) : LvD d -> j<=u ->
 (vL (dlam d) (dkap d) (valueAt d r u j)=gainAt (dlam d) u j*vL (dlam d) (dkap d) r)%Z.
Proof. intros D J. exact (lin3e573_order.mass_mark d r u j D J). Qed.
Lemma toll_at (d:ldat) (r:Z) (u j:nat) (V:Z) :
 LvD d -> lin3e38_sz.RegSz (dP d) -> (2<=dlam d)%Z -> (dkap d<=dlam d*4^Z.of_nat (dP d))%Z -> j<=u ->
 vL (dlam d) (dkap d) r=V -> (16*(dlam d*4^Z.of_nat (dP d))<=gainAt (dlam d) u j*V)%Z ->
 (tollL (dP d)<=valueAt d r u j)%Z.
Proof.
 intros D R L A J E H. subst V.
 pose proof (Z.le_trans _ _ _ (lin3e698_toll.toll_bound (dP d) (dlam d) (dkap d) R L A) H) as C.
 rewrite <-(mass_at d r u j D J) in C. revert C. generalize (valueAt d r u j) (tollL (dP d)). intros a b C.
 unfold vL in C. nia.
Qed.
Lemma gain_zero l u : gainAt l u 0=(l^Z.of_nat u)%Z.
Proof. unfold lin3e555_order.gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0%Z. rewrite Z.pow_0_r. ring. Qed.
Lemma vl_mono l kap a b : (1<l)%Z -> (vL l kap a<=vL l kap b)%Z -> (a<=b)%Z.
Proof. unfold vL. intros L H. nia. Qed.
Lemma under_mono (d:ldat) (r:Z) (v w:nat) : viable d r -> (1<dlam d)%Z -> v<=w ->
 (valueAt d r v 0<=valueAt d r w 0)%Z.
Proof.
 intros (D & _ & C & _) L VW. apply (vl_mono (dlam d) (dkap d) _ _ L).
 rewrite (mass_at d r v 0 D (Nat.le_0_l _)),(mass_at d r w 0 D (Nat.le_0_l _)),!gain_zero.
 apply Z.mul_le_mono_nonneg_r;[exact C|]. apply Z.pow_le_mono_r;lia.
Qed.
Import lin3e93_sweep lin3e34_tr lin3e41_fin lin3e288_reserve lin3e525_tick lin3h36_four lin3h51_adm lin3h40_route.
Section Rect.
Variables (d:ldat) (W:Z) (x:nat->Z) (U K:nat).
Hypothesis R : lin3x17_row.rowRect d W x U K.
Hypothesis Ra : rapid d.
Lemma rect_base : vL (dlam d) (dkap d) (x 0)=W.
Proof.
 destruct R as (_ & _ & _ & _ & _ & Hin & _). pose proof (Hin 0 (Nat.le_0_l _)) as M.
 unfold lin3h32_line.massG in M. rewrite M. change (Z.of_nat 0) with 0%Z. rewrite Z.pow_0_r. apply Z.mul_1_l.
Qed.
Lemma rect_value u j : 3*j<=2*u+2 -> u<=U -> j<=K -> (valueAt d (x 0) u j<=APz (dP d))%Z.
Proof.
 intros J0 HU HK. assert (J:j<=u) by lia. destruct R as (D & _ & _ & _ & _ & _ & Ht & _).
 destruct Ra as (_ & _ & _ & MA & _).
 assert (M:lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) u j) (valueAt d (x 0) u j)).
 { unfold lin3h32_line.massG. rewrite (mass_at d (x 0) u j D J),rect_base. reflexivity. }
 destruct (Ht u j _ J0 HU HK M) as ((_ & Hi) & _). lia.
Qed.
Theorem rect_prices u : dP d mod 4=0 -> (forall y,(dlam d*y+dkap d) mod 4=3)%Z -> 2<=u -> u<=S U -> u/2<=S K ->
 pricesFit d (x 0) u (u/2).
Proof.
 intros P4 Rs U2 HU HK.
 assert (Pl:plainRow d (x 0)) by exact (conj (lin3i37_row.rect_viable d W x U K R) (conj P4 Rs)).
 destruct u as [|u0];[exfalso;lia|].
 assert (Hh:S u0/2<=u0) by (pose proof (Nat.Div0.mul_div_le (S u0) 2);lia).
 apply (lin3e725_tag.tags_before d (x 0) u0 (S u0/2) Pl Hh).
 intros j J. pose proof (Nat.Div0.mul_div_le (S u0) 2). apply rect_value;lia.
Qed.
End Rect.
End lin3i43_cut.

Module lin3xe5_cut.
Import Znumtheory Zpow_facts lin3e27_geo lin3e9_unit lin3f10_guard lin3e221_loop lin3e93_sweep lin3e41_tow lin3e20_zone lin3e34_tr lin3e41_fin
 lin3e288_reserve lin3e525_tick lin3h36_four lin3h51_adm lin3h40_route lin3e35_kap lin3i43_cut.
Local Open Scope nat_scope.
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation P4 := (Pnx up9).
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation pricesFit := lin3e725_tag.pricesFit.
Local Notation plainRow := lin3e725_tag.plainRow.
Local Notation guardsW := lin3h97_scan.guardsW.
Local Notation viable := lin3e664_prefix.viable.
Local Notation rapid := lin3e318_three.rapid.
Local Notation lamT := lin3e39_inst.lamT.
Local Opaque lin3e227_relay.balanceAt lin3e573_order.valueAt.
Lemma retreat_two i : 2<=lin3e663_rate.retreat i.
Proof.
 destruct i as [|j];cbn [lin3e663_rate.retreat];[lia|].
 pose proof (Nat.pow_nonzero 4 j ltac:(lia)). lia.
Qed.
Section Cut.
Variables (d:ldat) (r:Z) (i u m jT:nat).
Hypothesis V : viable d r.
Hypothesis P4 : dP d mod 4=0.
Hypothesis Rs : (forall y,(dlam d*y+dkap d) mod 4=3)%Z.
Hypothesis Li : dlam d=lamT i.
Hypothesis Ra : rapid d.
Hypothesis Lu : lin3e695_drop.linedUp d.
Hypothesis Mk : lin3e695_turn.markedFrom d r u.
Hypothesis Tl : (tollL (dP d)<=lin3e570_row.rowPrice d r u)%Z.
Hypothesis Pf : pricesFit d r u (u/2).
Hypothesis U2 : 2<=u.
Hypothesis UM : u<m.
Hypothesis Pos : (valueAt d r (m-1) 0<=APz (dP d))%Z.
Hypothesis Two : jT+1<=u/2 /\ (tollL (dP d)<=valueAt d r u jT)%Z.
Lemma plain_cut : plainRow d r.
Proof. exact (conj V (conj P4 Rs)). Qed.
Lemma pos_cut v : u<=v -> v<m -> 0<wideMarker d r v.
Proof.
 intros A B. apply lin3i43_root.pos_wide;[lia|].
 destruct Ra as (L & _).
 exact (Z.le_trans _ _ _ (under_mono d r v (m-1) V ltac:(lia) ltac:(lia)) Pos).
Qed.
Lemma keep_cut t : lin3e716_iter.canKeep d r (u+t) (savedCount d r u (u/2) t).
Proof.
 destruct (lin3i37_row.turn_atoms d r u i V Ra Li Lu Mk Tl) as (F & Fo & Du & _).
 exact (lin3e716_iter.keep_later d r u (u/2) i V Li Ra Du ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia) F Fo Mk t).
Qed.
(* layer 0: the marker h is at most jT; below jT the old gap of two, at jT the toll is paid there *)
Lemma first_cut1 : wideMarker d r u+2<=u/2 \/ (wideMarker d r u<u/2 /\ (tollL (dP d)<=valueAt d r u (wideMarker d r u))%Z).
Proof.
 destruct Ra as (_ & _ & _ & _ & AT & _). destruct Two as [J T].
 pose proof (proj2 (lin3e663_drift.reached_bar d r u jT ltac:(lia) ltac:(lia))) as Wd.
 destruct (Nat.eq_dec (wideMarker d r u) jT) as [E|N];[right;rewrite E;split;[lia|exact T]|left;lia].
Qed.
Theorem cut_layers1 : guardsW d r u (u/2) (m-u).
Proof.
 destruct (lin3i37_row.turn_atoms d r u i V Ra Li Lu Mk Tl) as (F & Fo & Du & _).
 intros a A. cbv zeta. split;[apply pos_cut;lia|]. split;[exact (keep_cut a)|]. destruct a as [|a].
 - cbn [lin3e716_iter.savedCount]. rewrite Nat.add_0_r. split;[exact Pf|exact first_cut1].
 - pose proof V as (D & _ & C & _). pose proof (keep_cut a) as (_ & _ & Fa & _).
   destruct (lin3e663_drift.next_bar d r (u+a) i D C Li Fa) as [_ B].
   pose proof (retreat_two i) as R2. pose proof (pos_cut (u+S a) ltac:(lia) ltac:(lia)) as P. cbn [lin3e716_iter.savedCount].
   replace (u+S a) with (S (u+a)) in * by lia. split;[exact (lin3e725_tag.emitted_tags d r (u+a) plain_cut)|left;lia].
Qed.
Theorem cut_saved : savedCount d r u (u/2) (m-u)=wideMarker d r (m-1).
Proof.
 replace (m-u) with (S (m-1-u)) by lia. rewrite lin3i43_root.saved_last. f_equal. lia.
Qed.
Theorem cut_positive : 0<savedCount d r u (u/2) (m-u).
Proof. rewrite cut_saved. apply pos_cut;lia. Qed.
Theorem cut_last : pricesFit d r m (savedCount d r u (u/2) (m-u)).
Proof.
 rewrite cut_saved. pose proof (lin3e725_tag.emitted_tags d r (m-1) plain_cut) as H.
 replace (S (m-1)) with m in H by lia. exact H.
Qed.
End Cut.
End lin3xe5_cut.

(* 6 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie
 e232_to_e493_land e259_to_i38_budget e309_factors_to_numbers e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e331_pack_to_pack e343_to_e695_law
 e38_to_e579_speed e39_to_w08_pow e445_to_i49_final e448_to_f23_slots e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e648_to_x93_return
 e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e697_to_h22_four e714_to_x04_gap e725_space_to_space e734_to_x03_tape
 e736_to_x05_slot e741_to_v11_wordall e774_to_xf2_cut e786_to_v10_fold e83_to_e89_tokj f17_to_h93_rows f56_to_xe5_cut i03_to_v13_slot
 i03_to_zf0_contact i04_to_w08_occ i12_to_w12_guards w14_to_xf5_mark w22_to_xh1_guard.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation APz := lin3e9_unit.AP.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation pricesFit := lin3e725_tag.pricesFit.
Local Notation lamT := lin3e39_inst.lamT.

Module lin3w27_under.
Import List lin3e27_geo lin3e38_k2 lin3e83_law lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e555_order lin3e573_order
 lin3e669_origin lin3e696_last lin3e9_unit lin3i04_start lin3i20_start lin3e309_factors lin3w13_rootg lin3e570_row lin3e695_law.
Local Open Scope Z_scope.
Local Opaque lin3e547_product.startMass lin3e547_product.limitMass root_power base_power kap2K pK AP N1 N2 cL20 lin3e38_fin.M2K lin3h15_e504_hist.due
 upperP vL capital lowD lin3e227_upper.tollL.
Theorem under_ap_sharp k C m : (6<=k)%nat -> 64<=pK k -> (m<=C)%nat ->
 (1000*gainAt lam2 C m+31999)*Yq k 20 5*N1<=31999*(N2*base_power k) ->
 valueAt (lowD k 3) (due k 0%nat) C m<=AP (upperP k).
Proof.
 intros K P J H. destruct (bottom_ready k K) as [V R]. destruct V as (D & _).
 pose proof (lin3w22_mid.part_mass k _ 1000 31999 K P (lin3w22_mid.gain_nn C m) ltac:(lia) ltac:(lia) H) as M. rewrite <-Z.mul_assoc in M.
 pose proof (mass_mark (lowD k 3) (due k 0%nat) C m D J) as E. rewrite lin3w13_rootg.cap_row,lin3w13_rootg.mass_row,lin3w13_rootg.lam_row in E. rewrite <-E in M. clear E H.
 pose proof (lin3w13_rootg.kap_tiny k K) as A. rewrite lin3w13_rootg.limit_form in A,M. pose proof (lin3w13_rootg.kap_nn k K) as B.
 rewrite (lin3h78_wide.ap_form _ (lin3w13_rootg.reg_row k K)).
 pose proof (lin3w22_mid.upper_big k K) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 change (2^20) with 1048576 in Big. rewrite lin3w13_rootg.m2_form in A,M.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as Dv.
 revert A B M Dv Big Na. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k))
  (valueAt (lowD k 3) (due k 0%nat) C m). clear. intros. lia.
Qed.
End lin3w27_under.

Module lin3w35_link.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e331_unit lin3e716_iter lin3e766_roll lin3e729_slots lin3f27_link
 lin3f27_fold lin3h97_link lin3e93_sweep lin3i42_link lin3i42_low lin3i03_meter lin3i44_tape lin3v11_tierows lin3v13_scan lin3v13_link.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4
 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Theorem row_linkV_lo mg d r u m v f lo hi q s :
 let P:=dP d in
 rowGuardV mg d r u (u/2) m v f lo hi -> u<m -> lo<=q<=hi -> stateG mg P f q s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG (FE,3) v) q' e /\
  q<=q'+2 /\ q'<=q+rowGrow d r u m /\ q+(m-u)*(P+3)<=q'+2 /\
  forall T,den (rowRuns d r u m v T) 0inf=obj (den T 0inf).
Proof.
 intros P G Um Q H. unfold rowGuardV,rowGrow,rowRuns,afterPasses,midG in *. cbv zeta in G. fold P in G|-*.
 remember (m-u) as t eqn:Et.
 remember (savedCount d r u (u/2) t) as c eqn:Ec.
 destruct G as (R0 & R0' & L & Ok & Gd & [Len Tg] & Gk & Nv & Bg & Lo & Hi).
 assert (Lo64:64<=q) by (unfold Pnx in Lo;lia).
 pose proof (savedV_le d r u (u/2) t Gd) as Sv. rewrite <-Ec in Sv.
 destruct (gaps_G mg P f _ q s R0 L Tg Lo64 ltac:(rewrite Len;lia) ltac:(rewrite Len;exact Gk) H) as (e1 & E1 & M1).
 rewrite Len in M1.
 assert (Adj:gapAdjG f c<=1 /\ gapAdjG f c<=c) by (unfold gapAdjG;destruct c,(fst f);(clear;lia)).
 pose proof (trainM_ok _ _ _ E1) as Run1.
 destruct t as [|a];[exfalso;lia|].
 destruct (row_restV_lo mg d r u (u/2) (S a) v (gapsG f c) (q+c-gapAdjG f c) e1 R0 R0' L Ok Gd Nv Bg
   ltac:(fold P;lia) ltac:(fold P;lia) M1) as (o2 & l2 & e & q' & Run & M & W1 & W2 & W3 & D). fold P in M,W1,W2,W3,D. rewrite <-Ec in W3.
 do 3 eexists. exists q'.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run)|].
 split;[exact M|]. split;[(clear - Adj Et L Lo64 P Um W3;lia)|]. split;[lia|]. split;[lia|].
 intro T. rewrite trailRuns_den,markers,D. reflexivity.
Qed.
End lin3w35_link.

Module lin3xb7_link.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Definition linkOK mg P (f fl:gfront) lo hi (ws:list lin3f27_fold.rowD) : Prop := forall q s,
 lo+2*length ws<=q<=hi -> stateG mg P f q s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+Z.of_nat (length ws)) (liftP (length ws) P) fl q' e /\
  q<=q'+2*length ws /\ q'<=q+rowsGrow ws /\ q+rowsLowG ws<=q'+2*length ws /\
  forall T,den (rowsRuns ws T) 0inf=obj (den T 0inf).
Theorem link_rows mg P f lo hi ws : rowsOKG2 mg P f lo hi ws -> linkOK mg P f (rowsFrontG2 f ws) lo hi ws.
Proof. intros G q s Q H. exact (rows_linkG2_lo ws mg P f lo hi q s G Q H). Qed.
End lin3xb7_link.

Module lin3xs8_fee.
(* the fee cap of the root row for crossing ratio at least 6. *)
Import List lin3e699_pin lin3e27_geo lin3e38_sz lin3e38_k2 lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist
 lin3e555_order lin3e573_order lin3e669_origin lin3e9_unit lin3e699_guard lin3e93_sweep lin3i04_start lin3i20_start lin3e309_factors lin3w13_rootg
 lin3e653_find lin3e659_bound.
Local Open Scope Z_scope.
Local Opaque lin3e547_product.startMass lin3e547_product.limitMass root_power base_power kap2K pK AP N1 N2 cL20 lin3e38_fin.M2K lin3h15_e504_hist.due
 upperP vL capital lowD tollL.
Definition fee_ok6 (e:Z) : bool := (lam2+256)*lin3i04_start.N1<=?256*(lin3i04_start.N2*(e*(1021*256*1021)*lam2))*lam2.
Lemma fee_const6 : fee_ok6 6=true. Proof. vm_compute. reflexivity. Qed.
Lemma fee_alg6 l y n1 n2 e g b : 0<l -> 0<=y -> 0<=n1 -> 0<=n2 -> 0<=e -> l<=g -> (l+256)*n1<=256*(n2*(e*l))*l -> e*(l*g*y)<=b -> (g+256)*y*n1<=256*(n2*b).
Proof.
 intros L Y A B E G H T.
 assert (S1:256*n1*l<=256*n1*g) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (S2:l*((g+256)*n1)<=g*((l+256)*n1)) by lia.
 assert (S3:g*((l+256)*n1)<=g*(256*(n2*(e*l))*l)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (S4:(g+256)*n1<=256*(n2*(e*l))*g).
 { apply (Z.mul_le_mono_pos_l _ _ l L). refine (Z.le_trans _ _ _ S2 (Z.le_trans _ _ _ S3 _)). apply Z.eq_le_incl. ring. }
 refine (Z.le_trans _ (256*(n2*(e*(l*g*y))) ) _ _ _).
 - replace ((g+256)*y*n1) with (y*((g+256)*n1)) by ring. replace (256*(n2*(e*(l*g*y)))) with (y*(256*(n2*(e*l))*g)) by ring.
   apply Z.mul_le_mono_nonneg_l;assumption.
 - apply Z.mul_le_mono_nonneg_l;[discriminate|]. apply Z.mul_le_mono_nonneg_l;assumption.
Qed.
Local Transparent tollL.
Theorem fee_cap6 k : (6<=k)%nat -> 64<=pK k -> 6*(1021*256*1021*lin3e699_pin.measured k (lastTurn k))<=2^pK k ->
 valueAt (lowD k 3) (due k 0%nat) (S (lastTurn k)) 0-tollL (upperP k)<=64*p4 (upperP k).
Proof.
 intros K P B.
 assert (H:(1*gainAt lam2 (S (lastTurn k)) 0+256)*Yq k 20 5*N1<=256*(N2*base_power k)).
 { rewrite bp_form,Z.mul_1_l.
   unfold lin3e555_order.gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
   set (q:=lastTurn k) in *. clearbody q.
   assert (L0:0<lam2) by (vm_compute;reflexivity).
   assert (Yp:0<Yq k 20 5) by exact (yq_pos k K).
   assert (G:lam2<=lam2^Z.of_nat (S q)).
   { rewrite <-(Z.pow_1_r lam2) at 1. apply Z.pow_le_mono_r;[exact L0|lia]. }
   assert (E:lam2^Z.of_nat (q+2)=lam2*lam2^Z.of_nat (S q)).
   { replace (Z.of_nat (q+2)) with (Z.succ (Z.of_nat (S q))) by lia. apply Z.pow_succ_r. lia. }
   unfold lin3e699_pin.measured in B. rewrite E in B.
   apply (fee_alg6 lam2 (Yq k 20 5) N1 N2 (6*(1021*256*1021)) _ _ L0 (Z.lt_le_incl _ _ Yp) ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate) ltac:(discriminate) G).
   - apply Z.leb_le. exact fee_const6.
   - refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) B). ring. }
 pose proof (lin3w22_mid.part_mass k _ 1 256 K P (lin3w22_mid.gain_nn _ _) ltac:(lia) ltac:(lia) H) as M. rewrite Z.mul_1_l in M.
 destruct (bottom_ready k K) as [V R]. destruct V as (D & _).
 pose proof (mass_mark (lowD k 3) (due k 0%nat) (S (lastTurn k)) 0 D ltac:(lia)) as E. rewrite cap_row,mass_row,lam_row in E.
 rewrite <-E in M. clear E H.
 pose proof (kap_tiny k K) as A. rewrite limit_form in A,M. pose proof (kap_nn k K) as Kn.
 pose proof (lin3w22_mid.upper_big k K) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 change (2^20) with 1048576 in Big. rewrite m2_form in A,M.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as Dv.
 pose proof (reg_row k K) as Rg.
 assert (Tl:3*tollL (upperP k)=32*4^Z.of_nat (upperP k)-9*Z.of_nat (upperP k)-20).
 { unfold tollL. rewrite (lin3e38_sz.UK_R _ Rg). pose proof (lin3e38_sz.L_A _ Rg) as LA. lia. }
 rewrite p4_eq.
 revert A Kn M Dv Big Na Tl. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k))
  (valueAt (lowD k 3) (due k 0%nat) (S (lastTurn k)) 0) (tollL (upperP k)). clear. intros. lia.
Qed.
End lin3xs8_fee.

Module lin3xt0_visit.
(* The visit alone (register only, no level). A row whose toll is paid at its half marker satisfies the layer guards guardsV (lin3v13_scan) with the
   marker at u/2 at layer 0; its saved count is positive and its prices fit at the deadline. *)
Import lin3b2_rle lin3e41_tow lin3e20_zone.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation tollL := lin3e227_upper.tollL.
Local Opaque lin3e227_upper.tollL lin3e659_bound.wideMarker lin3e573_order.valueAt.
Section Tall.
Variables (d:ldat) (r:Z) (i u m:nat).
Hypothesis Pl : lin3e725_tag.plainRow d r.
Hypothesis Li : dlam d=lamT i.
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Lu : lin3e695_drop.linedUp d.
Hypothesis Mk : lin3e695_turn.markedFrom d r u.
Hypothesis Tl : (tollL (dP d)<=rowPrice d r u)%Z.
Hypothesis U2 : 2<=u.
Hypothesis UM : u<m.
Hypothesis Pos : (valueAt d r (m-1) 0<=APz (dP d))%Z.
Let V : lin3e664_prefix.viable d r := proj1 Pl.
(* Marker facts of a cut row, with no hypothesis on a second marker. *)
Lemma Pk v : u<=v -> v<m -> 0<wideMarker d r v.
Proof.
 intros A B. apply lin3i43_root.pos_wide;[lia|]. destruct Ra as (L & _).
 exact (Z.le_trans _ _ _ (lin3i43_cut.under_mono d r v (m-1) V ltac:(lia) ltac:(lia)) Pos).
Qed.
Lemma Kc t : lin3e716_iter.canKeep d r (u+t) (savedCount d r u (u/2) t).
Proof.
 destruct (lin3i37_row.turn_atoms d r u i V Ra Li Lu Mk Tl) as (F & Fo & Du & _).
 exact (lin3e716_iter.keep_later d r u (u/2) i V Li Ra Du ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia) F Fo Mk t).
Qed.
Lemma saved_tall : savedCount d r u (u/2) (m-u)=wideMarker d r (m-1).
Proof. replace (m-u) with (S (m-1-u)) by lia. rewrite lin3i43_root.saved_last. f_equal. lia. Qed.
Lemma positive_tall : 0<savedCount d r u (u/2) (m-u).
Proof. rewrite saved_tall. apply Pk;lia. Qed.
Lemma last_tall : pricesFit d r m (savedCount d r u (u/2) (m-u)).
Proof. rewrite saved_tall. pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as H. replace (S (m-1)) with m in H by lia. exact H. Qed.

End Tall.
End lin3xt0_visit.

Module lin3xt0_tall.
(* A cut row whose toll is paid at the half marker, with no further condition on the marker (row index i and level k are variables). Only tollL <=
   rowPrice d r u is asked, not the toll one or two markers below.
   tall_layers: the row satisfies guardsV (lin3v13_scan); tall_guard_lean: it satisfies rowGuardV (lin3v13_link), for any of the three entry fronts;
   linkAt: a row as one link in front of any later rows; links_ok: a list of such rows is a link.
   Paid, unpaid and tied rows (freeAt) and tall rows are all of the form linkAt, so they mix freely. *)
Import lin3b2_rle lin3e41_tow lin3e20_zone.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation PL := lin3e38_lvl.PL.
Local Notation FE := lin3f27_link.FE.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation gfront := lin3i42_link.gfront.
Local Notation rowD := lin3f27_fold.rowD.
Local Notation botG := lin3i42_link.botG.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation linkOK := lin3xb7_link.linkOK.
Local Notation liftP := lin3f27_fold.liftP.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation freeAt := lin3w12_guards.freeAt.
Local Opaque lin3e227_upper.tollL lin3e659_bound.wideMarker lin3e573_order.valueAt.
Section Tall.
Variables (d:ldat) (r:Z) (i u m:nat).
Hypothesis Pl : lin3e725_tag.plainRow d r.
Hypothesis Li : dlam d=lamT i.
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Lu : lin3e695_drop.linedUp d.
Hypothesis Mk : lin3e695_turn.markedFrom d r u.
Hypothesis Tl : (tollL (dP d)<=rowPrice d r u)%Z.
Hypothesis Pf : pricesFit d r u (u/2).
Hypothesis U2 : 2<=u.
Hypothesis UM : u<m.
Hypothesis Pos : (valueAt d r (m-1) 0<=APz (dP d))%Z.
Let V : lin3e664_prefix.viable d r := proj1 Pl.
(* Marker facts of a cut row, with no hypothesis on a second marker. *)
Lemma Pk v : u<=v -> v<m -> 0<wideMarker d r v.
Proof.
 intros A B. apply lin3i43_root.pos_wide;[lia|]. destruct Ra as (L & _).
 exact (Z.le_trans _ _ _ (lin3i43_cut.under_mono d r v (m-1) V ltac:(lia) ltac:(lia)) Pos).
Qed.
Lemma Kc t : lin3e716_iter.canKeep d r (u+t) (savedCount d r u (u/2) t).
Proof.
 destruct (lin3i37_row.turn_atoms d r u i V Ra Li Lu Mk Tl) as (F & Fo & Du & _).
 exact (lin3e716_iter.keep_later d r u (u/2) i V Li Ra Du ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia) F Fo Mk t).
Qed.
Lemma saved_tall : savedCount d r u (u/2) (m-u)=wideMarker d r (m-1).
Proof. replace (m-u) with (S (m-1-u)) by lia. rewrite lin3i43_root.saved_last. f_equal. lia. Qed.
Lemma positive_tall : 0<savedCount d r u (u/2) (m-u).
Proof. rewrite saved_tall. apply Pk;lia. Qed.
Lemma last_tall : pricesFit d r m (savedCount d r u (u/2) (m-u)).
Proof. rewrite saved_tall. pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as H. replace (S (m-1)) with m in H by lia. exact H. Qed.
(* At the first date the marker is at most u/2, and if it is u/2 the toll is paid there. *)
Lemma first_any : wideMarker d r u<u/2 \/ (wideMarker d r u=u/2 /\ (tollL (dP d)<=valueAt d r u (wideMarker d r u))%Z).
Proof.
 pose proof (proj1 (lin3e664_prefix.usable d r u V)) as Le. cbv zeta in Le.
 destruct (Nat.eq_dec (wideMarker d r u) (u/2)) as [E|N];[right|left;lia].
 split;[exact E|]. rewrite E. exact Tl.
Qed.
Theorem tall_layers : lin3v13_scan.guardsV d r u (u/2) (m-u).
Proof.
 intros a A. cbv zeta. split;[apply Pk;lia|]. split;[exact (Kc a)|]. destruct a as [|a].
 - cbn [lin3e716_iter.savedCount]. rewrite Nat.add_0_r. split;[exact Pf|]. right. split;[reflexivity|exact first_any].
 - pose proof V as (D & _ & C & _). pose proof (Kc a) as (_ & _ & Fa & _).
   destruct (lin3e663_drift.next_bar d r (u+a) i D C Li Fa) as [_ B].
   pose proof (lin3xe5_cut.retreat_two i) as R2. pose proof (Pk (u+S a) ltac:(lia) ltac:(lia)) as P. cbn [lin3e716_iter.savedCount].
   replace (u+S a) with (S (u+a)) in * by lia. split;[exact (lin3e725_tag.emitted_tags d r (u+a) Pl)|]. left. left. lia.
Qed.
(* the same with the four lean facts at the date as premise (lin3ya2_lean.row_lean gives them for every row) *)
Theorem tall_guard_lean (k:nat) mg (v:lin3e257_budget.fields) (fr:lin3f27_link.front) lo hi :
 6<=k -> i<=k -> dP d=PL k (S i) -> (lin3f56_lean.clearOK d r u /\ lin3f27_link.paidOK d r u /\ lin3f27_link.midOK d r u /\ lin3f27_link.leanOK d r u) -> rOK mg -> rOK (mg+1) -> botOKG (dP d) (FE,3) v ->
 Z.to_nat (mg-536870912)+(lin3e20_zone.Pnx (dP d)+39)<=lo -> hi+rowGrow d r u m+3<=limit (dP d) -> lin3v13_link.rowGuardV mg d r u (u/2) m v (fr,3) lo hi.
Proof.
 intros K I EP Lean R0 R1 Bg Lo Hi.
 destruct Lean as (_ & HA & HB & HC).
 assert (P128:128<=dP d) by (rewrite EP;pose proof (proj1 (lin3e38_lvl.regPL k (S i) ltac:(lia))) as F;lia).
 pose proof positive_tall as CP. pose proof last_tall as La.
 unfold lin3v13_link.rowGuardV. cbv zeta.
 split;[exact R0|]. split;[exact R1|]. split;[exact P128|].
 split;[intros _;exact (conj P128 (conj Lu (conj HA (conj HB HC))))|]. split;[exact tall_layers|]. split;[exact La|].
 destruct (savedCount d r u (u/2) (m-u)) as [|c] eqn:Ec;[exfalso;lia|].
 split;[unfold lin3i42_link.gapsOKG;cbn [fst snd];destruct fr;auto|].
 split;[intros _;destruct fr;cbn;split;try reflexivity;discriminate|].
 split;[|exact (conj Lo Hi)]. replace (m-u) with (S (m-1-u)) by lia. exact Bg.
Qed.
End Tall.
(* One row in front of any later rows: from front f to front f' *)
Definition linkAt mg (w:rowD) (f f':gfront) : Prop := let '(d,r,u,m,v):=w in forall fl lo hi ws,
 Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo+2*length ws -> hi+rowGrow d r u m+4<=limit (dP d) ->
 linkOK (mg+1)%Z (Pnx (dP d)) f' fl lo (hi+rowGrow d r u m) ws -> linkOK mg (dP d) f fl lo hi (w::ws).
Theorem link_cons mg d r u m v (f f' fl:gfront) lo hi ws :
 (forall q s,lo+2*length ws<=q<=hi -> lin3i42_link.stateG mg (dP d) f q s -> exists obj len e q',lin3i03_meter.StepM s obj len e /\
   lin3i42_link.stateG (mg+1) (Pnx (dP d)) f' q' e /\ q<=q'+2 /\ q'<=q+rowGrow d r u m /\ q+(m-u)*(dP d+3)<=q'+2 /\
   forall T,den (lin3f27_link.rowRuns d r u m v T) 0inf=obj (den T 0inf)) ->
 linkOK (mg+1)%Z (Pnx (dP d)) f' fl lo (hi+rowGrow d r u m) ws -> linkOK mg (dP d) f fl lo hi ((d,r,u,m,v)::ws).
Proof.
 intros One Rest q s Q H. cbn [length] in Q.
 destruct (One q s ltac:(lia) H) as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
 destruct (Rest q1 e1 ltac:(lia) M1) as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & W2' & V2 & D2).
 exists (fun x:side=>o1 (o2 x)),(l1+l2),e2,q2. cbn [length lin3f27_fold.liftP lin3f27_fold.rowsGrow lin3f27_fold.rowsRuns lin3i42_low.rowsLowG].
 split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[replace (mg+Z.of_nat (S (length ws)))%Z with (mg+1+Z.of_nat (length ws))%Z by lia;exact M2|].
 split;[lia|]. split;[lia|]. split;[lia|]. intro T. rewrite D1,D2. reflexivity.
Qed.
Theorem free_link mg w f f' : freeAt mg w f f' -> linkAt mg w f f'.
Proof.
 destruct w as [[[[d r] u] m] v]. intros (G & Fr) fl lo hi ws Lo Hi Rest. refine (link_cons mg d r u m v f f' fl lo hi ws _ Rest).
 intros q s Q H. rewrite <-Fr. exact (lin3v11_tierows.row_linkG2_lo mg d r u m v f _ hi q s (G _ hi Lo Hi) Q H).
Qed.
Theorem guard_link mg d r u m v f f' : u<m -> botG (FE,3) v=f' ->
 (forall lo hi,Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+rowGrow d r u m+4<=limit (dP d) -> lin3v13_link.rowGuardV mg d r u (u/2) m v f lo hi) -> linkAt mg (d,r,u,m,v) f f'.
Proof.
 intros Um Fr G fl lo hi ws Lo Hi Rest. refine (link_cons mg d r u m v f f' fl lo hi ws _ Rest).
 intros q s Q H. rewrite <-Fr. exact (lin3w35_link.row_linkV_lo mg d r u m v f _ hi q s (G _ hi Lo Hi) Um Q H).
Qed.
Fixpoint linksAt (mg:Z) (P:nat) (f:gfront) (ws:list rowD) (fs:list gfront) : Prop := match ws,fs with
 | [],[] => True
 | w::ws',f'::fs' => (let '(d,_,_,_,_):=w in dP d=P) /\ linkAt mg w f f' /\ linksAt (mg+1)%Z (Pnx P) f' ws' fs'
 | _,_ => False end.
Theorem links_ok ws : forall fs mg P f lo hi, linksAt mg P f ws fs -> Z.to_nat (mg+Z.of_nat (length ws)-536870912)+(liftP (length ws) P+39)<=lo -> hi+rowsGrow ws+4<=limit P -> linkOK mg P f (List.last fs f) lo hi ws.
Proof.
 induction ws as [|w ws IH];intros fs mg P f lo hi A Lo Hi.
 - destruct fs;[|destruct A]. exact (lin3xb7_link.link_rows mg P f lo hi [] I).
 - destruct fs as [|f' fs];[destruct A|]. destruct w as [[[[d r] u] m] v]. cbn [linksAt] in A. destruct A as (EP & One & Rest). subst P.
   cbn [length lin3f27_fold.liftP lin3f27_fold.rowsGrow] in Lo,Hi. rewrite lin3i48_level.last_cons.
   apply One;[pose proof (lin3i49_form.lift_le (length ws) (Pnx (dP d)));lia|lia|]. apply IH;[exact Rest|clear -Lo;lia|].
   pose proof (lin3i49_form.limit_mono (dP d) (Pnx (dP d)) ltac:(unfold Pnx;lia)). lia.
Qed.
(* A tall row as a link, from the facts that lin3f59_rows.basicRow gives for every row. *)
Theorem tall_link_lean k i mg d r u m (fr:lin3f27_link.front) j s :
 6<=k -> i<=k -> dlam d=lamT i -> dP d=PL k (S i) -> lin3f59_rows.basicRow (d,r,u,m,lin3e729_caller.returnFields d r u) ->
 lin3e318_three.rapid d -> lin3e695_turn.markedFrom d r u -> (lin3f56_lean.clearOK d r u /\ lin3f27_link.paidOK d r u /\ lin3f27_link.midOK d r u /\ lin3f27_link.leanOK d r u) -> u<m -> (tollL (dP d)<=rowPrice d r u)%Z -> (valueAt d r (m-1) 0<=APz (dP d))%Z ->
 s<=3 -> u=lin3e565_seed.thirdDate j+s -> rOK mg -> rOK (mg+1) -> linkAt mg (d,r,u,m,lin3e729_caller.returnFields d r u) (fr,3) (lin3w12_rowg.frontOf s,3).
Proof.
 intros K I El Ep B Ra Mk Lean Um Tl Zr S3 Es R0 R1. pose proof B as (_ & R & Pl & _ & Lu & _).
 destruct (lin3w12_rowg.slot_any d r j s u R (proj1 (proj2 Pl)) ltac:(rewrite El;apply lin3e40_w4.lamT_ge) S3 Es (fun a A=>lin3i12_fee.basic_early _ _ _ _ _ a B A)) as (Bg & Fb).
 assert (U9:9<=u) by (rewrite Es;unfold lin3e565_seed.thirdDate;lia).
 apply guard_link;[exact Um|exact Fb|]. intros lo hi Lo Hi.
 exact (tall_guard_lean d r i u m Pl El Ra Lu Mk Tl (lin3i17_zone.cut_gaps d r u m _ B ltac:(lia)) ltac:(lia) Um Zr k mg _ fr lo hi K I Ep Lean R0 R1 Bg Lo ltac:(lia)).
Qed.
End lin3xt0_tall.

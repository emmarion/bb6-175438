(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e202_to_i05_turn
 e20_to_ex5_tie e259_to_i38_budget e289_to_f80_f31_ten e331_pack_to_pack e343_to_e695_law e39_to_w08_pow e445_to_i49_final e448_to_f23_slots
 e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e697_to_h22_four e708_to_x04_series
 e714_to_x04_gap e724_to_f80_f23_bottom e725_space_to_space e732_to_v12_mid e734_to_x03_tape e736_to_x05_slot e772_to_xu8_three exv_to_exv_rows
 exv_to_yb1_paid f14_to_v16_word f17_to_h93_rows f56_to_xe5_cut i03_to_zf0_contact i12_to_w12_guards i24_to_x05_three v18_to_xf4_cut v23_to_x04_dec
 w14_to_x04_exits w14_to_xf5_mark w14_to_y03_kid w24_to_xs9_two w41_to_xt7_root xi2_to_xu0_walk xs7_to_xw4_visit xt0_knum_to_knum.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FE := lin3f27_link.FE.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation rowsLink4 := lin3v23_rowt.rowsLink4.
Local Notation returnFields := lin3e729_caller.returnFields.

Module lin3xw1_row.
(* One row of the child as a link, for any row index j >= 1, from the row's kind alone. The child reads a row with its own step relation (StepOKL, head
   digit 0 on KE), so the links of lin3xv6_link (StepM) do not serve; the kinds of lin3xv6_kind do, they are numbers.
   even_keep : an unpaid even row keeps its markers one date later.
   low_guard : any row unpaid at a date 2 mod 4, as a guard of the child.
   kid_link : when the kind of row j is a fact and not Carry, row j is a link rowsLink4, for any margin and front. *)
Import List lin3e41_tow lin3e42_fast lin3e9_unit lin3e20_zone lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation slotFee := lin3e767_fund.slotFee.
Local Notation paidFields := lin3f34_rows.paidFields.
Local Notation rowFront4 := lin3v23_rowt.rowFront4.
Local Opaque lin3e227_upper.tollL AP valueAt wideMarker lin3e570_row.rowPrice lin3e93_sweep.p4 lin3e111_marg.BQ lin3e671_law.rootDate.
Section Even.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Local Notation m := (rM k j).
Hypothesis Lr : x<m.
Hypothesis E : lin3xu0_walk.evenRow d r x m.
Theorem even_keep : lin3f57_rear.shortKeep d r (S x) (m-S x).
Proof.
 destruct E as (Ev & Jm & X12 & Cap & Tl & Toll & H0 & Last).
 destruct (lin3xu0_row.row_ready k j (PeanoNat.Nat.lt_le_incl _ _ K) J Lr) as (V & Li & Rp & Du & Line & Mk).
 pose proof (lin3xd7_spent.half_evenS x Ev) as Half.
 assert (Du1:lin3e665_align.durable d r (S x)) by (intros v i Hv Hi;apply Du;[lia|rewrite <-Half;exact Hi]).
 assert (Mk1:lin3e695_turn.markedFrom d r (S x)) by (intros v i Hv Hi;apply Mk;[lia|rewrite <-Half;exact Hi]).
 pose proof (proj2 (lin3e695_edge.first_iff d r (S x) V Rp) Toll) as Fi.
 pose proof (lin3e695_edge.forced_fit d r (S x) Rp Fi) as Fo.
 split;[exists (S j);exact Li|]. split;[exact Du1|]. split;[exact Fi|]. split;[exact Fo|]. split;[exact Mk1|].
 refine (lin3f58_keep.markers_from_last d r (S x) (m-S x) (S j) V Li (lin3i49_form.retreat_two (S j)) Fo H0 _).
 intros _. replace (S x+(m-S x)-1) with (m-1) by lia. exact Last.
Qed.
Lemma row_capital : (0<=lin3e573_order.capital d r)%Z.
Proof.
 destruct (lin3xu0_row.row_is k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as (_ & _ & _ & _ & Em). unfold lin3e573_order.capital. rewrite Em. exact (Z.lt_le_incl _ _ (lin3w11_mass.massR_pos k j ltac:(lia))).
Qed.
Lemma even_half : wideMarker d r x=x/2.
Proof.
 destruct E as (_ & _ & _ & Cap & _). apply lin3w17_two.wide_full;[exact (proj1 (proj1 (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J)))|exact row_capital|exact Cap].
Qed.
Lemma price_nonneg : (0<=rowPrice d r x)%Z.
Proof.
 pose proof (proj1 (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J)) as V'. pose proof (Nat.Div0.mul_div_le x 2).
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V'))))) (lin3e669_align.floor_value d r x (x/2) V' ltac:(lia))).
Qed.
Hypothesis M4 : x mod 4=2.
Hypothesis Cl : lin3f56_lean.clearOK d r (S x).
Local Notation v := (paidFields (dP d) (rowPrice d r x) (slotFee d r x)).
Theorem spent_bottom : lin3f54_fee.botGuard2 (dP d) FE v.
Proof.
 pose proof (lin3xu0_walk.spent_slot k j m (PeanoNat.Nat.lt_le_incl _ _ K) J Lr E M4) as Bg. unfold paidFields,lin3e767_walk.spentSlot in Bg|-*. cbn [lin3i42_link.botOKG] in Bg.
 destruct Bg as (_ & D4 & _ & Pb & _ & Rb).
 pose proof (lin3xu0_row.row_reg k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as R. pose proof (lin3xu0_row.row_wide k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Wd. assert (L128:128<=dP d) by lia.
 pose proof (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Pl. destruct E as (_ & _ & X12 & _ & Tl & _).
 pose proof (lin3x04_spent.toll_eleven (dP d) R) as Te. pose proof price_nonneg as Y0.
 assert (Yb:(0<=rowPrice d r x<=11*4^Z.of_nat (dP d))%Z) by (change (rowPrice d r x<tollL (dP d))%Z in Tl;lia).
 assert (Ym:(rowPrice d r x mod 4=3)%Z) by exact (lin3e725_tag.plain_digit d r x (x/2) Pl (Nat.div_lt x 2 ltac:(lia) ltac:(lia))).
 pose proof (fun q Q=>lin3x04_gap.gap_large2 (dP d) (rowPrice d r x) q R D4 L128 (conj Yb Ym) Q) as G2. cbv zeta in G2.
 assert (Z0:0<=limit (2*dP d+1)) by lia.
 cbn [lin3f54_fee.botGuard2 lin3f31_ten.botGuard1 lin3f27_link.botGuard]. split;[reflexivity|]. split.
 - unfold lin3f27_link.bigGap. split;[intros q Q;exact (proj1 (proj1 (G2 q Q)))|]. split;[exact (proj2 (proj1 (G2 0 Z0)))|exact (proj2 (G2 0 Z0))].
 - unfold lin3f27_link.wordOK. cbv zeta. pose proof (fun q Q=>lin3f23_bottom.merged_word (dP d) _ q R L128 Pb Rb Q) as H. cbv zeta in H.
   destruct (H 0 Z0) as (B1 & _ & N1). split;[exact B1|]. split;[|split;[exact (proj2 (proj1 (proj2 (H 0 Z0))))|exact N1]]. intros q Q. exact (proj1 (proj1 (proj2 (H q Q)))).
Qed.
Theorem low_guard mg fr lo hi : rOK mg -> rOK (mg+2) -> 64<=lo -> Z.to_nat (mg-536870912)+(Pnx (dP d)+37)<=lo -> hi+rowGrow d r (S x) m+3<=limit (dP d) ->
 lin3f55_rows.rowGuard2 mg d r (S x) m v fr lo hi.
Proof.
 intros R0 R2 L64 Lo Hi. pose proof (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Pl. pose proof (lin3xu0_row.row_wide k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Wd. pose proof (lin3xu0_row.row_rapid k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Rp.
 pose proof (lin3xd7_spent.half_evenS x (proj1 E)) as Half. pose proof even_half as Wx. pose proof even_keep as Kp. destruct E as (_ & Jm & X12 & _ & _ & _ & _ & Last).
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 assert (F0:lin3e725_tag.pricesFit d r (S x) (S x/2)) by (rewrite Half,<-Wx;exact (lin3e725_tag.emitted_tags d r x Pl)).
 pose proof (lin3x04_lowrow.guards_first d r (S x) (m-S x) Pl Rp F0 Kp) as Gd.
 assert (Sv:lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)=wideMarker d r (m-1)).
 { destruct (m-S x) as [|t] eqn:Et;[lia|]. cbn [lin3e716_iter.savedCount]. f_equal. lia. }
 unfold lin3f55_rows.rowGuard2. cbv zeta. rewrite Sv.
 split;[exact R0|]. split;[exact R2|]. split;[lia|]. split;[exact (lin3xu0_row.row_lined k j (PeanoNat.Nat.lt_le_incl _ _ K) J)|]. split;[intros _;exact (conj Hp (conj Hm He))|]. split;[exact Gd|]. split.
 { pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. exact Tg. }
 split;[intros _;destruct (wideMarker d r (m-1));[lia|destruct fr;discriminate]|]. split.
 { destruct (m-S x) as [|t] eqn:Et;[lia|]. cbn [lin3f27_link.midFront]. exact spent_bottom. }
 split;[exact L64|]. split;[lia|exact Hi].
Qed.
End Even.
Definition kidF (k j:nat) (f:lin3f27_link.front) : lin3f27_link.front := match kindOf k j with
 | Odd => if rU k j mod 4=?1 then FV else F1 | Spent => F1 | Carry => FE
 | _ => rowFront4 (rD k j) (rR k j) (rU k j) (rM k j) (returnFields (rD k j) (rR k j) (rU k j)) f end.
Definition kidV (k j:nat) := rowV k j false (kindOf k j).
Theorem kid_link k j mg fr lo hi : 7<=k -> j+4<=k -> Good k j -> kindOf k j<>Carry -> (1<=mg)%Z -> 64<=lo -> Z.to_nat (mg+2-536870912)+(Pnx (dP (rD k j))+37)<=lo ->
 hi+lin3f27_fold.rowsGrow [kidV k j]+3<=limit (dP (rD k j)) -> rowsLink4 mg (dP (rD k j)) fr lo hi [kidV k j] (kidF k j fr).
Proof.
 intros K J (U13 & F & Z0) Nc M1 L64 Lo Hi. pose proof (lin3xu0_row.row_basic k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as B0. set (d:=rD k j) in *. set (r:=rR k j) in *. set (x:=rU k j) in *. set (m:=rM k j) in *.
 assert (R0:rOK mg) by (unfold lin3f10_guard.rOK;lia). assert (R2:rOK (mg+2)) by (unfold lin3f10_guard.rOK;lia).
 assert (Old:(kindOf k j=Tie \/ kindOf k j=Paid \/ kindOf k j=Tall) -> rowsLink4 mg (dP d) fr lo hi [(d,r,x,m,returnFields d r x)] (rowFront4 d r x m (returnFields d r x) fr)).
 { intro H.
   assert (Hi':hi+rowGrow d r x m+3<=limit (dP d)).
   { unfold kidV,rowV,lim in Hi. cbv zeta in Hi. destruct H as [H|[H|H]];rewrite H in Hi;cbn [lin3f27_fold.rowsGrow] in Hi;rewrite Nat.add_0_r in Hi;exact Hi. }
   destruct H as [H|H].
   2:{ assert (F':x<m /\ (tollL (dP d)<=rowPrice d r x)%Z) by (destruct H as [H|H];rewrite H in F;exact F). destruct F' as (Lt & Pd).
     exact (lin3xt0_krow.tall_link4_lean k (S j) mg d r x m fr lo hi K ltac:(lia) B0 (lin3xu0_row.row_lam k j (PeanoNat.Nat.lt_le_incl _ _ K) J) (lin3xu0_row.row_size k j (PeanoNat.Nat.lt_le_incl _ _ K) J) (lin3xu0_row.row_rapid k j (PeanoNat.Nat.lt_le_incl _ _ K) J)
       (lin3xu0_row.row_marked k j (PeanoNat.Nat.lt_le_incl _ _ K) J Lt) ltac:(lia) (lin3ya2_lean.row_lean k j x (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) (le_n _)) Lt Pd Z0 R0 R2 L64 ltac:(lia) Hi'). }
   assert (Kr:lin3xt0_krow.kidRow k (d,r,x,m,returnFields d r x)).
   { split;[lia|]. left. rewrite H in F. cbn [Fact] in F. symmetry. exact F. }
   refine (lin3xt0_krow.rows_link5 k [(d,r,x,m,returnFields d r x)] K mg (dP d) fr lo hi M1 (Z.le_refl _) L64 _ _ (conj eq_refl I) (List.Forall_cons _ B0 (List.Forall_nil _)) (List.Forall_cons _ Kr (List.Forall_nil _))).
   - cbn [length lin3f27_fold.liftP]. change (Z.of_nat 1) with 1%Z. replace (mg+2*1-536870912)%Z with (mg+2-536870912)%Z by lia. exact Lo.
   - cbn [lin3f27_fold.rowsGrow]. rewrite Nat.add_0_r. exact Hi'. }
 assert (Lo':Z.to_nat (mg-536870912)+(Pnx (dP d)+37)<=lo) by lia.
 unfold kidV,kidF,rowV,lim in *. cbv zeta in *. destruct (kindOf k j) eqn:Ek;[exact (Old (or_intror (or_introl eq_refl)))|exact (Old (or_intror (or_intror eq_refl)))|exact (Old (or_introl eq_refl))| | |exfalso;exact (Nc eq_refl)];
  fold d r x m in Hi,F|-*;cbn [Fact] in F;cbv zeta in F.
 - destruct F as (G & O). unfold lin3xe2_row.lowOf in *. cbn [lin3f27_fold.rowsGrow] in Hi. rewrite Nat.add_0_r in Hi.
   pose proof (lin3xe2_row.ready_durable d r x m (S j) G O) as Du. pose proof G as (R & A & M & Lm & Rp & Ln & Mk & Hr & X9 & Fu & Cl). pose proof O as (Od & Jm & Cap & Ch & Toll & H0 & Last).
   assert (Gd:lin3w07_rowp.rowGuard3 mg d r (S x) m (lin3w36_row.crossOf d r x) fr lo hi) by (eapply lin3w36_row.cross_guard;eassumption).
   assert (Fr:lin3f27_link.rowFront d r (S x) m (lin3w36_row.crossOf d r x) fr=(if x mod 4=?1 then FV else F1)) by (eapply lin3w36_row.cross_front;eassumption).
   pose proof (lin3v23_rowt.rows_link_of4 [(d,r,S x,m,lin3w36_row.crossOf d r x)] mg (dP d) fr lo hi (conj eq_refl (conj (or_introl Gd) I))) as L1.
   cbn [lin3v23_rowt.rowsFront4] in L1. rewrite (lin3v23_rowt.front4_three _ _ _ _ _ _ _ _ _ Gd),Fr in L1. exact L1.
 - destruct F as (Ev & M4 & _). cbn [lin3f27_fold.rowsGrow] in Hi. rewrite Nat.add_0_r in Hi.
   assert (Lt:x<m) by (destruct Ev as (_ & Jm & _);lia).
   pose proof (low_guard k j K J Lt Ev M4 (lin3ya2_lean.row_clear k j (S x) (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) ltac:(fold x;lia)) mg fr lo hi R0 R2 L64 Lo' Hi) as Gd. fold d r x m in Gd.
   pose proof (lin3v23_rowt.rows_link_of4 [(d,r,S x,m,paidFields (dP d) (rowPrice d r x) (slotFee d r x))] mg (dP d) fr lo hi (conj eq_refl (conj (or_introl (or_introl Gd)) I))) as L1.
   cbn [lin3v23_rowt.rowsFront4] in L1. rewrite (lin3v23_rowt.front4_three _ _ _ _ _ _ _ _ _ (or_introl Gd)) in L1.
   unfold lin3f27_link.rowFront in L1. destruct Ev as (_ & Jm & _). destruct (m-S x) as [|t] eqn:Et;[lia|]. exact L1.
Qed.
End lin3xw1_row.

Module lin3ya4_car1.
(* The child reads a paid row with its deadline raised by one, any row index j.
   gone_read : a paid row walked one date past its deadline m, where marker 0 is gone (lin3exv_edge.spentMark): one turn with nothing saved, then the old
   walk. raised_link : row j paid, deadline raised, as a rowsLink4 from FE, with the front of the unraised row. *)
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e42_fast lin3e9_unit lin3e20_zone lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link.
Local Notation frontAt := lin3f27_link.frontAt.
Local Notation botMg := lin3f27_link.botMg.
Local Notation botFront := lin3f27_link.botFront.
Local Notation rowRuns := lin3f27_link.rowRuns.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation kidF := lin3xw1_row.kidF.
Local Opaque AP valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e671_law.rootDate.
Local Transparent lin3f27_link.rowRuns lin3e766_roll.afterPasses lin3f27_link.rowGrow lin3e716_iter.savedCount lin3e716_iter.rearAfter.
Lemma rear_S d r u h a B : lin3e716_iter.rearAfter d r u h (S a) B=lin3e716_rear.putRear d r (u+a) (lin3e716_iter.savedCount d r u h a) (lin3e716_iter.rearAfter d r u h a B).
Proof. reflexivity. Qed.
Section Raised.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Hypothesis G : Good k j.
Hypothesis Pd : kindOf k j=Paid.
Hypothesis Rs : raisedOK k j.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Local Notation v := (returnFields (rD k j) (rR k j) (rU k j)).
Theorem gone_read mg f lo hi q s : (valueAt d r m 0>AP P)%Z -> rOK mg -> rOK (mg+2) -> 64<=lo -> Z.to_nat (mg-536870912)+(Pnx P+37)<=lo -> hi+(rowGrow d r x m+(P+3))+3<=limit P -> lo<=q<=hi ->
 lin3f17_row.rowAt mg P f q 3 s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\ frontAt (mg+botMg v) (Pnx P) (botFront FE v) q' e /\ q<=q'<=q+rowGrow d r x (S m) /\
  forall T,den (rowRuns d r x (S m) v T) 0inf=obj (den T 0inf).
Proof.
 intros Ov0 R0 R2 L64 Lo Hi Q M. destruct G as (U13 & F & Z0). rewrite Pd in F. destruct F as (Lt & Tl).
 destruct Rs as [Sv|(Ov & C64 & A0 & A1)];[(clear - Ov0 Sv;lia)|].
 pose proof (lin3xu0_row.row_basic k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as B. pose proof (lin3xu0_row.row_wide k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Wd. pose proof (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Pl. pose proof (lin3xu0_row.row_rapid k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Rp.
 pose proof (lin3xu0_row.row_lined k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Lu. pose proof (lin3xu0_row.row_marked k j (PeanoNat.Nat.lt_le_incl _ _ K) J Lt) as Mk0. pose proof (lin3xu0_row.row_lam k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as El.
 destruct (lin3ya2_lean.row_lean k j x (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) (le_n _)) as (Cl & HA & HB & HC).
 destruct (lin3xi2_gone.ap_room k j d r (PeanoNat.Nat.lt_le_incl _ _ K) (lin3xu0_row.row_is k j (PeanoNat.Nat.lt_le_incl _ _ K) J)) as (Ar & Au). destruct (lin3xu0_row.row_ready k j (PeanoNat.Nat.lt_le_incl _ _ K) J Lt) as (Vi & Li & _ & _ & _ & Mk).
 assert (W0:wideMarker d r m=0) by exact (lin3x92_cap.marker_gone d r m Ov).
 assert (Two:1<wideMarker d r (m-1)) by (apply lin3xf5_mark.marker_two;[apply (Nat.div_le_lower_bound (m-1) 2 2);(clear - Lt U13;lia)|(clear - Z0;lia)|(clear - A1 Ar;lia)]).
 pose proof (proj2 (lin3e695_edge.first_iff d r x Vi Rp) Tl) as Fi. pose proof (lin3e695_edge.forced_fit d r x Rp Fi) as Fo.
 pose proof (lin3e716_turn.digits_from d r (S j) x Vi Li Mk Fo m ltac:(lia)) as Dg.
 pose proof (lin3i17_zone.cut_gaps d r x m _ B ltac:(lia)) as Pf.
 pose proof (lin3xt0_kvis.tall_layersOK d r (S j) x m Pl El Rp Lu Mk0 Tl Pf ltac:(lia) Lt Z0) as Ly.
 assert (La:lin3e725_tag.pricesFit d r m (lin3e716_iter.savedCount d r x (x/2) (m-x))) 
  by (replace (m-x) with (S (m-x-1)) by (clear - Lt;lia);cbn [lin3e716_iter.savedCount];replace (x+(m-x-1)) with (m-1) by (clear - Lt U13;lia);pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as H;replace (S (m-1)) with m in H by (clear - Lt U13;lia);exact H).
 pose proof (lin3xt0_kvis.slot_basic d r x m B ltac:(lia)) as Sl. assert (L:128<=P) by (clear - Wd;lia). assert (R1:(1<=mg)%Z) by (unfold lin3f10_guard.rOK in R0;lia).
 assert (Sc:lin3e716_iter.savedCount d r x (x/2) (S m-x)=0) by (replace (S m-x) with (S (m-x)) by (clear - Lt;lia);cbn [lin3e716_iter.savedCount];replace (x+(m-x)) with m by (clear - Lt;lia);exact W0).
 unfold lin3f27_link.rowGrow,lin3f27_link.rowRuns,lin3e766_roll.afterPasses in *. rewrite Sc in *. change (lin3e594_prefix.passGaps d r (S m) 0) with (@nil N). cbn [lin3e20_zone.trailRuns].
 remember (m-x-1) as a eqn:Ea0. assert (Ea:m-x=S a) by lia. assert (Eb:S m-x=S (S a)) by (clear - Ea Ea0 Lt;lia). rewrite Eb,(Nat.mul_succ_l (S a)). rewrite Ea in La,Hi.
 set (c:=lin3e716_iter.savedCount d r x (x/2) (S a)) in *.
 assert (C1:1<c) by (unfold c;cbn [lin3e716_iter.savedCount];replace (x+a) with (m-1) by (clear - Ea Ea0 Lt U13;lia);exact Two).
 assert (Cu:c<=x/2).
 { pose proof Ly as Ly2. unfold lin3w24_tight.layersOK in Ly2. cbv zeta in Ly2. destruct Ly2 as (_ & Hh & _ & _ & Sw). assert (Sv:lin3e716_iter.savedCount d r (S x) (wideMarker d r x) a<=wideMarker d r x) by (eapply lin3w24_tight.guards_saved;[exact L|exact Sw]). unfold c. rewrite lin3w14_rewind.saved_shift. lia. }
 pose proof (Nat.Div0.div_le_upper_bound x 2 x ltac:(clear - U13;lia)) as X2.
 destruct (lin3xf5_read.gone_zeroL d r x mg f m c q 3 s R1 L Lu HB HC ltac:(clear - Lt;lia) W0 C1 La Dg ltac:(clear - L64 Lt Q;lia) ltac:(clear - C1 Cu Ea0 Hi Lt Q Wd c;lia) Ov
   (fun T0=>lin3x92_scan.zero_fee d r x m (q+P+1) Pl Cl ltac:(clear - Lt;lia) ltac:(clear - Ea Ea0 Lt U13;lia) ltac:(clear - C1 Cu Ea0 Hi Lt Q Wd c;lia) W0 T0 ltac:(rewrite lin3e93_sweep.p4_eq;pose proof Rp as (_ & _ & _ & W1 & W2 & _);assert (0<4^Z.of_nat P)%Z by (apply Z.pow_pos_nonneg;(clear - L;lia));(clear - Ar C64 Lt W2;lia))) M)
  as (o1 & l1 & e1 & Run1 & M1 & D1).
 destruct (lin3xt0_kvis.rewind_f d r x L Lu HA HB HC mg x (x/2) a false (q+P+3+c+(if f then 1 else 0)) e1 R1 (le_n x) Ly ltac:(clear -L64 Q;lia) ltac:(destruct f;(clear - Hi Lt Q Wd c;lia)) M1)
   as (o2 & l2 & e2 & y & Run2 & End & Sz & _ & D2). fold c in Sz.
 assert (Yr:q<=y /\ y<=q+S a*(P+3)+(P+3)+x/2+1) by (destruct f;(clear - C1 Cu Ea0 Lt Sz Wd c;lia)).
 assert (Bt:exists o l e q',lin3f79_base.StepOKL e2 o l e /\ frontAt (mg+botMg v) (Pnx P) (botFront FE v) q' e /\ y<=q'<=y+3*P+9 /\ forall T,den (lin3e729_slots.slotRuns P v T) 0inf=o (den T 0inf)).
 { destruct End as [M2|M2].
   - exact (lin3w24_slot.slot_from_E mg P v y e2 R0 R2 L Sl ltac:(clear - C1 Cu Ea0 Lo Lt Q Sz Wd c;lia) ltac:(clear - C1 Hi Lt Q Yr c;lia) M2).
   - exact (lin3w24_slot.slot_from_V mg P v y e2 R0 R2 L Sl ltac:(clear - C1 Cu Ea0 Lo Lt Q Sz Wd c;lia) ltac:(clear - C1 Hi Lt Q Yr c;lia) M2). }
 destruct Bt as (o & l & e & q' & Run & M3 & W & D). do 3 eexists. exists q'.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run))|]. split;[exact M3|]. split;[(clear - C1 Cu Ea0 Lt Sz W Wd Yr c;lia)|].
 intro T. rewrite rear_S. fold c. replace (x+S a) with m by (clear - Ea Ea0 Lt;lia). rewrite D1,D2,D. reflexivity.
Qed.
(* the row as a link: the old front, whatever happened to marker 0 *)
Theorem raised_link mg lo hi : (1<=mg)%Z -> 64<=lo -> Z.to_nat (mg+2-536870912)+(Pnx P+37)<=lo -> hi+(rowGrow d r x m+(P+3+m))+3<=limit P -> rowsLink4 mg P FE lo hi [rowV k j true Paid] (kidF k j FE).
Proof.
 intros M1 L64 Lo Hi. destruct G as (U13 & F & Z0). rewrite Pd in F. destruct F as (Lt & Tl).
 pose proof (lin3xu0_row.row_basic k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as B. pose proof (lin3xu0_level.raise_grow d r x m ltac:(lia)) as Gr.
 assert (R0:rOK mg) by (unfold lin3f10_guard.rOK;lia). assert (R2:rOK (mg+2)) by (unfold lin3f10_guard.rOK;lia).
 assert (Fr:kidF k j FE=botFront FE v).
 { unfold kidF. rewrite Pd. unfold lin3v23_rowt.rowFront4,lin3f27_link.midFront. replace (m-x) with (S (m-x-1)) by lia. destruct v as [[[a1 a2] [a3|]] [a4|]];reflexivity. }
 rewrite Fr. unfold rowV,lim. cbv zeta. destruct (Z_le_gt_dec (valueAt d r m 0) (AP P)) as [Sv|Gn].
 - assert (B':lin3f59_rows.basicRow (d,r,x,S m,v)) by exact (conj eq_refl (proj2 B)).
   pose proof (lin3xt0_krow.tall_link4_lean k (S j) mg d r x (S m) FE lo hi K ltac:(lia) B' (lin3xu0_row.row_lam k j (PeanoNat.Nat.lt_le_incl _ _ K) J) (lin3xu0_row.row_size k j (PeanoNat.Nat.lt_le_incl _ _ K) J) (lin3xu0_row.row_rapid k j (PeanoNat.Nat.lt_le_incl _ _ K) J)
    (lin3xu0_row.row_marked k j (PeanoNat.Nat.lt_le_incl _ _ K) J Lt) ltac:(lia) (lin3ya2_lean.row_lean k j x (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) (le_n _)) ltac:(lia) Tl ltac:(replace (S m-1) with m by lia;exact Sv) R0 R2 L64 ltac:(lia) ltac:(lia)) as L1.
   replace (lin3v23_rowt.rowFront4 d r x (S m) v FE) with (botFront FE v) in L1; [exact L1|].
   unfold lin3v23_rowt.rowFront4,lin3f27_link.midFront. replace (S m-x) with (S (m-x)) by lia. destruct v as [[[a1 a2] [a3|]] [a4|]];reflexivity.
 - split.
   { intros _. cbn [lin3f27_fold.rowsMg]. pose proof (lin3f27_fold.botMg_bound v). unfold lin3f10_guard.rOK in *. lia. }
   intros q s Q H. destruct (gone_read mg false lo hi q s Gn R0 R2 L64 ltac:(lia) ltac:(lia) Q H) as (o & l & e & q' & Run & Mg & W & D).
   exists o,l,e,q'. cbn [lin3f27_fold.rowsMg length lin3f27_fold.liftP lin3f27_fold.rowsGrow lin3f27_fold.rowsRuns]. split;[exact Run|]. split;[exact Mg|]. split;[lia|exact D].
Qed.
End Raised.
End lin3ya4_car1.

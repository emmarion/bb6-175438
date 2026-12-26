(* lin3xw1_row (stage lin3xw1, CHILD COVER AFTER THE STOP): ONE ROW OF THE CHILD AS A LINK, any row index j >= 1, from the row's kind alone.
   The child reads a row with its own step relation (StepOKL, head digit 0 on KE), so the links of lin3xv6 (StepM) do not serve; the kinds and gaps of a row (lin3xv6_kind) do, they are numbers.
   even_keep   : an unpaid even row one date later keeps its markers (lin3xu0_walk.even_form's content in the form the child asks for).
   low_guard   : ANY row at date 2 mod 4, unpaid, as a guard of the child (lin3xs6_z_x04_lowrow.low_row_guard2 was row two only).
   kid_link    : the kind of row j is a fact and not Carry -> row j is a link rowsLink4, any margin, any front.
   No level cap, no width, no test. *)
From L3 Require lin3xs6_z_x04_lowrow lin3x04_lowrow lin3xs6_z_v23_rowt lin3v23_rowt lin3ya8_z_xt0_krow lin3xt0_krow lin3xu0_row lin3xu0_walk lin3xu0_state lin3xe2_row lin3xs6_z_w36_row lin3xv6_kind lin3xv6_link lin3xs6_z_f55_rows lin3xs6_z_w07_rowp lin3xs6_z_f10_guard lin3f54_fee lin3f31_ten lin3f34_rows lin3e767_fund lin3e767_walk lin3x04_spent lin3x04_gap lin3f57_rear lin3f59_rows lin3w48_c_w14_dec.
From BusyCoq Require Individual62.
From L3 Require lin3w11_mass lin3f23_bottom lin3f56_lean lin3e669_align lin3w11_rows lin3w48_c_w17_two lin3w36_row lin3e664_prefix lin3e729_caller lin3e671_law lin3e105_skel lin3e111_marg lin3e42_fast lin3e695_line lin3e695_edge lin3e695_turn lin3e665_align lin3e725_tag lin3e722_place lin3e723_intro lin3e722_price lin3f27_link lin3f27_fold lin3e714_train lin3e716_iter lin3e570_row lin3e227_upper lin3e318_three lin3f58_keep lin3i49_form lin3i12_fee lin3xd7_spent lin3e93_sweep.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e9_unit lin3e20_zone lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation slotFee := lin3e767_fund.slotFee.
Local Notation paidFields := lin3f34_rows.paidFields.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation rowsLink4 := lin3xs6_z_v23_rowt.rowsLink4.
Local Notation rowFront4 := lin3v23_rowt.rowFront4.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Opaque tollL AP valueAt wideMarker rowPrice lin3e93_sweep.p4 lin3e111_marg.BQ lin3e671_law.rootDate.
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
 destruct (lin3xu0_row.row_ready k j K J Lr) as (V & Li & Rp & Du & Line & Mk).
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
 destruct (lin3xu0_row.row_is k j K J) as (_ & _ & _ & _ & Em). unfold lin3e573_order.capital. rewrite Em. exact (Z.lt_le_incl _ _ (lin3w11_mass.massR_pos k j ltac:(lia))).
Qed.
Lemma even_half : wideMarker d r x=x/2.
Proof.
 destruct E as (_ & _ & _ & Cap & _). apply lin3w48_c_w17_two.wide_full;[exact (proj1 (proj1 (lin3xu0_row.row_plain k j K J)))|exact row_capital|exact Cap].
Qed.
Lemma price_nonneg : (0<=rowPrice d r x)%Z.
Proof.
 pose proof (proj1 (lin3xu0_row.row_plain k j K J)) as V'. pose proof (Nat.Div0.mul_div_le x 2).
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V'))))) (lin3e669_align.floor_value d r x (x/2) V' ltac:(lia))).
Qed.
Hypothesis M4 : x mod 4=2.
Hypothesis Cl : lin3f56_lean.clearOK d r (S x).
Local Notation v := (paidFields (dP d) (rowPrice d r x) (slotFee d r x)).
Theorem spent_bottom : lin3f54_fee.botGuard2 (dP d) FE v.
Proof.
 pose proof (lin3xu0_walk.spent_slot k j m K J Lr E M4) as Bg. unfold paidFields,lin3e767_walk.spentSlot in Bg|-*. cbn [lin3i42_link.botOKG] in Bg.
 destruct Bg as (_ & D4 & _ & Pb & _ & Rb).
 pose proof (lin3xu0_row.row_reg k j K J) as R. pose proof (lin3xu0_row.row_wide k j K J) as Wd. assert (L128:128<=dP d) by lia.
 pose proof (lin3xu0_row.row_plain k j K J) as Pl. destruct E as (_ & _ & X12 & _ & Tl & _).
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
 lin3xs6_z_f55_rows.rowGuard2 mg d r (S x) m v fr lo hi.
Proof.
 intros R0 R2 L64 Lo Hi. pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_wide k j K J) as Wd. pose proof (lin3xu0_row.row_rapid k j K J) as Rp.
 pose proof (lin3xd7_spent.half_evenS x (proj1 E)) as Half. pose proof even_half as Wx. pose proof even_keep as Kp. destruct E as (_ & Jm & X12 & _ & _ & _ & _ & Last).
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 assert (F0:lin3e725_tag.pricesFit d r (S x) (S x/2)) by (rewrite Half,<-Wx;exact (lin3e725_tag.emitted_tags d r x Pl)).
 pose proof (lin3x04_lowrow.guards_first d r (S x) (m-S x) Pl Rp F0 Kp) as Gd.
 assert (Sv:lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)=wideMarker d r (m-1)).
 { destruct (m-S x) as [|t] eqn:Et;[lia|]. cbn [lin3e716_iter.savedCount]. f_equal. lia. }
 unfold lin3xs6_z_f55_rows.rowGuard2. cbv zeta. rewrite Sv.
 split;[exact R0|]. split;[exact R2|]. split;[lia|]. split;[exact (lin3xu0_row.row_lined k j K J)|]. split;[intros _;exact (conj Hp (conj Hm He))|]. split;[exact Gd|]. split.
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
 intros K J (U13 & F & Z0) Nc M1 L64 Lo Hi. pose proof (lin3xu0_row.row_basic k j K J) as B0. set (d:=rD k j) in *. set (r:=rR k j) in *. set (x:=rU k j) in *. set (m:=rM k j) in *.
 assert (R0:rOK mg) by (unfold lin3xs6_z_f10_guard.rOK;lia). assert (R2:rOK (mg+2)) by (unfold lin3xs6_z_f10_guard.rOK;lia).
 assert (Old:(kindOf k j=Tie \/ kindOf k j=Paid \/ kindOf k j=Tall) -> rowsLink4 mg (dP d) fr lo hi [(d,r,x,m,returnFields d r x)] (rowFront4 d r x m (returnFields d r x) fr)).
 { intro H.
   assert (Hi':hi+rowGrow d r x m+3<=limit (dP d)).
   { unfold kidV,rowV,lim in Hi. cbv zeta in Hi. destruct H as [H|[H|H]];rewrite H in Hi;cbn [lin3f27_fold.rowsGrow] in Hi;rewrite Nat.add_0_r in Hi;exact Hi. }
   destruct H as [H|H].
   2:{ assert (F':x<m /\ (tollL (dP d)<=rowPrice d r x)%Z) by (destruct H as [H|H];rewrite H in F;exact F). destruct F' as (Lt & Pd).
     exact (lin3ya8_z_xt0_krow.tall_link4_lean k (S j) mg d r x m fr lo hi K ltac:(lia) B0 (lin3xu0_row.row_lam k j K J) (lin3xu0_row.row_size k j K J) (lin3xu0_row.row_rapid k j K J)
       (lin3xu0_row.row_marked k j K J Lt) ltac:(lia) (lin3ya2_lean.row_lean k j x K J ltac:(lia) (le_n _)) Lt Pd Z0 R0 R2 L64 ltac:(lia) Hi'). }
   assert (Kr:lin3xt0_krow.kidRow k (d,r,x,m,returnFields d r x)).
   { split;[lia|]. left. rewrite H in F. cbn [Fact] in F. symmetry. exact F. }
   refine (lin3ya8_z_xt0_krow.rows_link5 k [(d,r,x,m,returnFields d r x)] K mg (dP d) fr lo hi M1 (Z.le_refl _) L64 _ _ (conj eq_refl I) (List.Forall_cons _ B0 (List.Forall_nil _)) (List.Forall_cons _ Kr (List.Forall_nil _))).
   - cbn [length lin3f27_fold.liftP]. change (Z.of_nat 1) with 1%Z. replace (mg+2*1-536870912)%Z with (mg+2-536870912)%Z by lia. exact Lo.
   - cbn [lin3f27_fold.rowsGrow]. rewrite Nat.add_0_r. exact Hi'. }
 assert (Lo':Z.to_nat (mg-536870912)+(Pnx (dP d)+37)<=lo) by lia.
 unfold kidV,kidF,rowV,lim in *. cbv zeta in *. destruct (kindOf k j) eqn:Ek;[exact (Old (or_intror (or_introl eq_refl)))|exact (Old (or_intror (or_intror eq_refl)))|exact (Old (or_introl eq_refl))| | |exfalso;exact (Nc eq_refl)];
  fold d r x m in Hi,F|-*;cbn [Fact] in F;cbv zeta in F.
 - destruct F as (G & O). unfold lin3xe2_row.lowOf in *. cbn [lin3f27_fold.rowsGrow] in Hi. rewrite Nat.add_0_r in Hi.
   pose proof (lin3xe2_row.ready_durable d r x m (S j) G O) as Du. pose proof G as (R & A & M & Lm & Rp & Ln & Mk & Hr & X9 & Fu & Cl). pose proof O as (Od & Jm & Cap & Ch & Toll & H0 & Last).
   assert (Gd:lin3xs6_z_w07_rowp.rowGuard3 mg d r (S x) m (lin3w36_row.crossOf d r x) fr lo hi) by (eapply lin3xs6_z_w36_row.cross_guard;eassumption).
   assert (Fr:lin3f27_link.rowFront d r (S x) m (lin3w36_row.crossOf d r x) fr=(if x mod 4=?1 then FV else F1)) by (eapply lin3w36_row.cross_front;eassumption).
   pose proof (lin3xs6_z_v23_rowt.rows_link_of4 [(d,r,S x,m,lin3w36_row.crossOf d r x)] mg (dP d) fr lo hi (conj eq_refl (conj (or_introl Gd) I))) as L1.
   cbn [lin3v23_rowt.rowsFront4] in L1. rewrite (lin3xs6_z_v23_rowt.front4_three _ _ _ _ _ _ _ _ _ Gd),Fr in L1. exact L1.
 - destruct F as (Ev & M4 & _). cbn [lin3f27_fold.rowsGrow] in Hi. rewrite Nat.add_0_r in Hi.
   assert (Lt:x<m) by (destruct Ev as (_ & Jm & _);lia).
   pose proof (low_guard k j K J Lt Ev M4 (lin3ya2_lean.row_clear k j (S x) K J ltac:(lia) ltac:(fold x;lia)) mg fr lo hi R0 R2 L64 Lo' Hi) as Gd. fold d r x m in Gd.
   pose proof (lin3xs6_z_v23_rowt.rows_link_of4 [(d,r,S x,m,paidFields (dP d) (rowPrice d r x) (slotFee d r x))] mg (dP d) fr lo hi (conj eq_refl (conj (or_introl (or_introl Gd)) I))) as L1.
   cbn [lin3v23_rowt.rowsFront4] in L1. rewrite (lin3xs6_z_v23_rowt.front4_three _ _ _ _ _ _ _ _ _ (or_introl Gd)) in L1.
   unfold lin3f27_link.rowFront in L1. destruct Ev as (_ & Jm & _). destruct (m-S x) as [|t] eqn:Et;[lia|]. exact L1.
Qed.

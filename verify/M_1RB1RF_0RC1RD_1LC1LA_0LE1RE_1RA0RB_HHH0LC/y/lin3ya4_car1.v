(* lin3ya4_car1, by hand (stage lin3ya4): THE CHILD READS A CARRY ROW, AND THE ROW ABOVE IT WITH ITS DEADLINE RAISED BY ONE, any row index j.
   carry_read  : an unpaid even row at date 0 mod 4 (deadline at least four dates on), from ANY front, with its exact count: t = m-x-1 turns, x/2 markers, one gap; exit front FE.
   gone_read   : a paid row walked one date past its deadline m, where marker 0 is gone (lin3exv_edge.spentMark): one turn with nothing saved, then the old walk.  No condition on the markers to spare (the line's gone_tall is not needed here).
   raised_link : row j paid, deadline raised -> rowsLink4 from FE, with the front of the unraised row.   raised_links : and any rows above it without Carry.
   No level cap, no width, no test. *)
From L3 Require lin3ya2_lean.
From L3 Require lin3xw1_row lin3xu0_level lin3v23_rowt lin3f59_rows lin3xt0_krow lin3ya8_z_xt0_krow lin3f27_fold lin3ya8_z_xt0_kvis lin3xt0_kvis lin3xs6_z_xf5_read lin3xf5_mark lin3x92_cap lin3x92_scan lin3xi2_gone lin3e695_edge lin3e716_turn lin3i43_lean lin3i17_zone lin3w24_tight lin3w14_rewind lin3xs6_z_w24_slot lin3w11_size lin3xs6_z_f27_link lin3xs6_z_f17_row lin3xs6_z_f80_f26_generic lin3xs6_z_f23_read lin3e20_zone lin3e331_unit lin3e729_slots lin3e766_roll lin3e716_rear lin3f34_rows.
From L3 Require lin3f56_lean lin3e729_caller lin3e671_law lin3e111_marg lin3e695_edge lin3e725_tag lin3f27_link lin3f27_fold lin3e714_train lin3e716_iter lin3e570_row lin3e227_upper lin3xd7_spent lin3e93_sweep.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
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
Local Notation frontAt := lin3xs6_z_f27_link.frontAt.
Local Notation botMg := lin3f27_link.botMg.
Local Notation botFront := lin3f27_link.botFront.
Local Notation rowRuns := lin3f27_link.rowRuns.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation kidF := lin3xw1_row.kidF.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Transparent lin3f27_link.rowRuns lin3e766_roll.afterPasses lin3f27_link.rowGrow lin3e716_iter.savedCount lin3e716_iter.rearAfter.
Lemma rear_S d r u h a B : lin3e716_iter.rearAfter d r u h (S a) B=lin3e716_rear.putRear d r (u+a) (lin3e716_iter.savedCount d r u h a) (lin3e716_iter.rearAfter d r u h a B).
Proof. reflexivity. Qed.
Section Carry.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Hypothesis G : Good k j.
Hypothesis Cy : kindOf k j=Carry.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Theorem carry_read mg fr y s : rOK mg -> rOK (mg+1) -> x+5<=m -> 64<=y -> Pnx P+37+Z.to_nat (mg-536870912)<=y+4*(P+3) -> y+(m-S x)*(P+3)+2*m+6<=limit P -> frontAt mg P fr y s ->
 exists obj len e y',lin3f79_base.StepOKL s obj len e /\ frontAt (mg+1) (Pnx P) FE y' e /\ y<=y'<=y+(m-S x)*(P+3)+x/2+2 /\
  forall T,den (rowsRuns [rowV k j false Carry] T) 0inf=obj (den T 0inf).
Proof.
 intros R0 R2 Far Y64 Yl Hi H. destruct G as (U13 & F & _). rewrite Cy in F. cbn [Fact] in F. cbv zeta in F. destruct F as (Ev & M4 & C5 & _). assert (Lr:x<m) by lia.
 pose proof (lin3xu0_walk.bare_slot k j m K J Lr Ev M4 C5) as Bs. pose proof (lin3xw1_row.even_keep k j K J Lr Ev) as Kp. pose proof (lin3xw1_row.even_half k j K J Lr Ev) as Wx.
 pose proof (lin3ya2_lean.row_clear k j (S x) K J ltac:(lia) ltac:(lia)) as Cl.
 pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_wide k j K J) as Wd. pose proof (lin3xu0_row.row_rapid k j K J) as Rp. pose proof (lin3xu0_row.row_reg k j K J) as Rg.
 pose proof (lin3xd7_spent.half_evenS x (proj1 Ev)) as Half. destruct Ev as (_ & Jm & X12 & _ & _ & _ & _ & Last).
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 assert (F0:lin3e725_tag.pricesFit d r (S x) (S x/2)) by (rewrite Half,<-Wx;exact (lin3e725_tag.emitted_tags d r x Pl)).
 pose proof (lin3x04_lowrow.guards_first d r (S x) (m-S x) Pl Rp F0 Kp) as Gd.
 assert (Sv:lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)=wideMarker d r (m-1)).
 { destruct (m-S x) as [|t] eqn:Et;[lia|]. cbn [lin3e716_iter.savedCount]. f_equal. lia. }
 assert (Tg:lin3e725_tag.pricesFit d r m (wideMarker d r (m-1))) by (pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg;replace (S (m-1)) with m in Tg by lia;exact Tg).
 set (c:=wideMarker d r (m-1)) in *.
 assert (Cm:c<=m) by (pose proof (lin3w11_size.wide_half d r (m-1));pose proof (Nat.Div0.div_le_upper_bound (m-1) 2 (m-1) ltac:(lia));unfold c;lia).
 pose proof (Nat.Div0.div_le_upper_bound x 2 x ltac:(lia)) as X2. assert (L:128<=P) by lia. assert (R1:(1<=mg)%Z) by (unfold lin3xs6_z_f10_guard.rOK in R0;lia).
 destruct Tg as [Len Tg]. set (pr:=(m-S x)*(P+3)) in *.
 assert (Pr:4*(P+3)<=pr) by (apply Nat.mul_le_mono_r;lia).
 destruct (lin3xs6_z_f27_link.gaps_front mg P fr _ y s R1 L Tg Y64 ltac:(rewrite Len;lia) H) as (e1 & E1 & M1). rewrite Len in M1. pose proof (lin3f27_link.gapAdj_le fr c) as Adj.
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 set (f:=match fr with F1=>true | _=>false end).
 assert (M1':lin3xs6_z_f17_row.rowAt mg P f (y+c-lin3f27_link.gapAdj fr c) 3 e1).
 { unfold f. destruct c as [|c0];[lia|]. unfold lin3xs6_z_f27_link.frontAt in M1. destruct fr;exact M1. }
 destruct (lin3xs6_z_f80_f26_generic.row_rewind_c d r (S x) L (lin3xu0_row.row_lined k j K J) Hp Hm He mg (S x) (S x/2) (m-S x) R1 (le_n _) Gd f (y+c-lin3f27_link.gapAdj fr c) e1 ltac:(lia)
   ltac:(fold pr;rewrite Sv,Half;destruct f;lia) M1') as (o2 & l2 & e2 & w & Run2 & M2 & Sz & D2).
 fold pr in Sz. rewrite Sv,Half in Sz. destruct (m-S x) as [|t] eqn:Et;[lia|]. cbn iota in M2,Sz.
 assert (W:y+pr+x/2-1<=w<=y+pr+x/2+1) by (destruct f;lia). clear Sz.
 pose proof (lin3xs6_z_f23_read.lift_any mg (lin3e93_sweep.p4 P) (Pnx P) lin3e93_sweep.KE 0 w 3 e2 R0 ltac:(apply lin3f27_link.p4_nonneg) ltac:(lia) M2) as M3.
 unfold lin3xu0_walk.bareSlot,lin3f34_rows.extraFields in Bs. cbv zeta in Bs. cbn [lin3i42_link.botOKG] in Bs. destruct Bs as (Bg0 & _).
 pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as LM.
 destruct (lin3xs6_z_f27_link.gaps_front (mg+1) (Pnx P) FE [_] w e2 ltac:(lia) ltac:(unfold Pnx;lia) (Forall_cons _ Bg0 (Forall_nil _)) ltac:(lia) ltac:(cbn [length];lia) M3) as (e3 & E3 & M5).
 cbn [length lin3f27_link.afterGaps lin3f27_link.gapAdj] in M5. pose proof (lin3f79_base.vtrainC_okL _ _ _ E3) as Run3.
 do 2 eexists. exists e3,(w+1).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[replace (w+1) with (w+1-0) by lia;exact M5|]. split;[lia|].
 intro T. unfold rowV,lim. cbv zeta. cbn [lin3f27_fold.rowsRuns]. unfold lin3f27_link.rowRuns,lin3e766_roll.afterPasses. rewrite Et,Sv,lin3e20_zone.trailRuns_den,lin3e331_unit.markers,D2.
 unfold lin3xu0_walk.bareSlot,lin3f34_rows.extraFields,lin3e729_slots.slotRuns. cbv zeta. rewrite lin3e20_zone.trailRuns_den. reflexivity.
Qed.
End Carry.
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
 lin3xs6_z_f17_row.rowAt mg P f q 3 s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\ frontAt (mg+botMg v) (Pnx P) (botFront FE v) q' e /\ q<=q'<=q+rowGrow d r x (S m) /\
  forall T,den (rowRuns d r x (S m) v T) 0inf=obj (den T 0inf).
Proof.
 intros Ov0 R0 R2 L64 Lo Hi Q M. destruct G as (U13 & F & Z0). rewrite Pd in F. destruct F as (Lt & Tl).
 destruct Rs as [Sv|(Ov & C64 & A0 & A1)];[lia|].
 pose proof (lin3xu0_row.row_basic k j K J) as B. pose proof (lin3xu0_row.row_wide k j K J) as Wd. pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_rapid k j K J) as Rp.
 pose proof (lin3xu0_row.row_lined k j K J) as Lu. pose proof (lin3xu0_row.row_marked k j K J Lt) as Mk0. pose proof (lin3xu0_row.row_lam k j K J) as El.
 destruct (lin3ya2_lean.row_lean k j x K J ltac:(lia) (le_n _)) as (Cl & HA & HB & HC).
 destruct (lin3xi2_gone.ap_room k j d r K (lin3xu0_row.row_is k j K J)) as (Ar & Au). destruct (lin3xu0_row.row_ready k j K J Lt) as (Vi & Li & _ & _ & _ & Mk).
 assert (W0:wideMarker d r m=0) by exact (lin3x92_cap.marker_gone d r m Ov).
 assert (Two:1<wideMarker d r (m-1)) by (apply lin3xf5_mark.marker_two;[apply (Nat.div_le_lower_bound (m-1) 2 2);lia|lia|lia]).
 pose proof (proj2 (lin3e695_edge.first_iff d r x Vi Rp) Tl) as Fi. pose proof (lin3e695_edge.forced_fit d r x Rp Fi) as Fo.
 pose proof (lin3e716_turn.digits_from d r (S j) x Vi Li Mk Fo m ltac:(lia)) as Dg.
 pose proof (lin3i17_zone.cut_gaps d r x m _ B ltac:(lia)) as Pf.
 pose proof (lin3xt0_kvis.tall_layersOK d r (S j) x m Pl El Rp Lu Mk0 Tl Pf ltac:(lia) Lt Z0) as Ly.
 assert (La:lin3e725_tag.pricesFit d r m (lin3e716_iter.savedCount d r x (x/2) (m-x))) 
  by (replace (m-x) with (S (m-x-1)) by lia;cbn [lin3e716_iter.savedCount];replace (x+(m-x-1)) with (m-1) by lia;pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as H;replace (S (m-1)) with m in H by lia;exact H).
 pose proof (lin3xt0_kvis.slot_basic d r x m B ltac:(lia)) as Sl. assert (L:128<=P) by lia. assert (R1:(1<=mg)%Z) by (unfold lin3xs6_z_f10_guard.rOK in R0;lia).
 assert (Sc:lin3e716_iter.savedCount d r x (x/2) (S m-x)=0) by (replace (S m-x) with (S (m-x)) by lia;cbn [lin3e716_iter.savedCount];replace (x+(m-x)) with m by lia;exact W0).
 unfold lin3f27_link.rowGrow,lin3f27_link.rowRuns,lin3e766_roll.afterPasses in *. rewrite Sc in *. change (lin3e594_prefix.passGaps d r (S m) 0) with (@nil N). cbn [lin3e20_zone.trailRuns].
 remember (m-x-1) as a eqn:Ea0. assert (Ea:m-x=S a) by lia. assert (Eb:S m-x=S (S a)) by lia. rewrite Eb,(Nat.mul_succ_l (S a)). rewrite Ea in La,Hi.
 set (c:=lin3e716_iter.savedCount d r x (x/2) (S a)) in *.
 assert (C1:1<c) by (unfold c;cbn [lin3e716_iter.savedCount];replace (x+a) with (m-1) by lia;exact Two).
 assert (Cu:c<=x/2).
 { pose proof Ly as Ly2. unfold lin3w24_tight.layersOK in Ly2. cbv zeta in Ly2. destruct Ly2 as (_ & Hh & _ & _ & Sw). assert (Sv:lin3e716_iter.savedCount d r (S x) (wideMarker d r x) a<=wideMarker d r x) by (eapply lin3w24_tight.guards_saved;[exact L|exact Sw]). unfold c. rewrite lin3w14_rewind.saved_shift. lia. }
 pose proof (Nat.Div0.div_le_upper_bound x 2 x ltac:(lia)) as X2.
 destruct (lin3xs6_z_xf5_read.gone_zeroL d r x mg f m c q 3 s R1 L Lu HB HC ltac:(lia) W0 C1 La Dg ltac:(lia) ltac:(lia) Ov
   (fun T0=>lin3x92_scan.zero_fee d r x m (q+P+1) Pl Cl ltac:(lia) ltac:(lia) ltac:(lia) W0 T0 ltac:(rewrite lin3e93_sweep.p4_eq;pose proof Rp as (_ & _ & _ & W1 & W2 & _);assert (0<4^Z.of_nat P)%Z by (apply Z.pow_pos_nonneg;lia);lia)) M)
  as (o1 & l1 & e1 & Run1 & M1 & D1).
 destruct (lin3ya8_z_xt0_kvis.rewind_f d r x L Lu HA HB HC mg x (x/2) a false (q+P+3+c+(if f then 1 else 0)) e1 R1 (le_n x) Ly ltac:(clear -L64 Q;lia) ltac:(destruct f;lia) M1)
   as (o2 & l2 & e2 & y & Run2 & End & Sz & _ & D2). fold c in Sz.
 assert (Yr:q<=y /\ y<=q+S a*(P+3)+(P+3)+x/2+1) by (destruct f;lia).
 assert (Bt:exists o l e q',lin3f79_base.StepOKL e2 o l e /\ frontAt (mg+botMg v) (Pnx P) (botFront FE v) q' e /\ y<=q'<=y+3*P+9 /\ forall T,den (lin3e729_slots.slotRuns P v T) 0inf=o (den T 0inf)).
 { destruct End as [M2|M2].
   - exact (lin3xs6_z_w24_slot.slot_from_E mg P v y e2 R0 R2 L Sl ltac:(lia) ltac:(lia) M2).
   - exact (lin3xs6_z_w24_slot.slot_from_V mg P v y e2 R0 R2 L Sl ltac:(lia) ltac:(lia) M2). }
 destruct Bt as (o & l & e & q' & Run & M3 & W & D). do 3 eexists. exists q'.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run))|]. split;[exact M3|]. split;[lia|].
 intro T. rewrite rear_S. fold c. replace (x+S a) with m by lia. rewrite D1,D2,D. reflexivity.
Qed.
(* the row as a link: the old front, whatever happened to marker 0 *)
Theorem raised_link mg lo hi : (1<=mg)%Z -> 64<=lo -> Z.to_nat (mg+2-536870912)+(Pnx P+37)<=lo -> hi+(rowGrow d r x m+(P+3+m))+3<=limit P -> rowsLink4 mg P FE lo hi [rowV k j true Paid] (kidF k j FE).
Proof.
 intros M1 L64 Lo Hi. destruct G as (U13 & F & Z0). rewrite Pd in F. destruct F as (Lt & Tl).
 pose proof (lin3xu0_row.row_basic k j K J) as B. pose proof (lin3xu0_level.raise_grow d r x m ltac:(lia)) as Gr.
 assert (R0:rOK mg) by (unfold lin3xs6_z_f10_guard.rOK;lia). assert (R2:rOK (mg+2)) by (unfold lin3xs6_z_f10_guard.rOK;lia).
 assert (Fr:kidF k j FE=botFront FE v).
 { unfold kidF. rewrite Pd. unfold lin3v23_rowt.rowFront4,lin3f27_link.midFront. replace (m-x) with (S (m-x-1)) by lia. destruct v as [[[a1 a2] [a3|]] [a4|]];reflexivity. }
 rewrite Fr. unfold rowV,lim. cbv zeta. destruct (Z_le_gt_dec (valueAt d r m 0) (AP P)) as [Sv|Gn].
 - assert (B':lin3f59_rows.basicRow (d,r,x,S m,v)) by exact (conj eq_refl (proj2 B)).
   pose proof (lin3ya8_z_xt0_krow.tall_link4_lean k (S j) mg d r x (S m) FE lo hi K ltac:(lia) B' (lin3xu0_row.row_lam k j K J) (lin3xu0_row.row_size k j K J) (lin3xu0_row.row_rapid k j K J)
    (lin3xu0_row.row_marked k j K J Lt) ltac:(lia) (lin3ya2_lean.row_lean k j x K J ltac:(lia) (le_n _)) ltac:(lia) Tl ltac:(replace (S m-1) with m by lia;exact Sv) R0 R2 L64 ltac:(lia) ltac:(lia)) as L1.
   replace (lin3v23_rowt.rowFront4 d r x (S m) v FE) with (botFront FE v) in L1; [exact L1|].
   unfold lin3v23_rowt.rowFront4,lin3f27_link.midFront. replace (S m-x) with (S (m-x)) by lia. destruct v as [[[a1 a2] [a3|]] [a4|]];reflexivity.
 - split.
   { intros _. cbn [lin3f27_fold.rowsMg]. pose proof (lin3f27_fold.botMg_bound v). unfold lin3xs6_z_f10_guard.rOK in *. lia. }
   intros q s Q H. destruct (gone_read mg false lo hi q s Gn R0 R2 L64 ltac:(lia) ltac:(lia) Q H) as (o & l & e & q' & Run & Mg & W & D).
   exists o,l,e,q'. cbn [lin3f27_fold.rowsMg length lin3f27_fold.liftP lin3f27_fold.rowsGrow lin3f27_fold.rowsRuns]. split;[exact Run|]. split;[exact Mg|]. split;[lia|exact D].
Qed.
End Raised.

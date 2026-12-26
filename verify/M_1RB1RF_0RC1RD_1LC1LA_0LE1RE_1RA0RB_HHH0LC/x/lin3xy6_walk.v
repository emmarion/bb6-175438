(* lin3xy6_walk, by hand (stage lin3xy6): THE CHILD WALKS AN UNPAID EVEN ROW WHOSE SLOT IT CAN READ, whatever the slot is and whatever the row's index.
   link      : one or more rows as a map B of runs, front fr in, front fo out, growth g, NO SIZE LOST (q <= q'): lin3xs6_z_v23_rowt.rowsLink4 with the tape as a variable.   link_app, link_rows (rowsLink4 is one), link_grow.
   even_walk : lin3ya4_car1.carry_read with the slot a hypothesis (lin3xy6_law.slot0) and without its condition on the deadline.
   carry_link : a Carry row, any index;   law_link : a spent row at a high price (lin3xy6_law.low_law);   lean_link : a leaning row (lin3ya4_lean0.lean_read).
   No level cap, no width, no test. *)
From L3 Require lin3xy6_law lin3xx7_law lin3ya4_lean0 lin3xv4_visit lin3xs6_z_v23_rowt lin3xw4_link lin3xv4_link lin3xv4_state lin3xs6_z_e714_reserve lin3xu0_walk.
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
Local Transparent lin3f27_link.rowRuns lin3e766_roll.afterPasses lin3f27_link.rowGrow lin3e716_iter.savedCount.
Local Notation slot0 := lin3xy6_law.slot0.
Definition link mg mg' P P' fr fo lo hi g (B:list run->list run) : Prop := forall q s,lo<=q<=hi -> frontAt mg P fr q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\ frontAt mg' P' fo q' e /\ q<=q'<=q+g /\ forall T,den (B T) 0inf=obj (den T 0inf).
Lemma link_app mg m1 m2 P P1 P2 fr f1 f2 lo hi g1 g2 B1 B2 : link mg m1 P P1 fr f1 lo hi g1 B1 -> link m1 m2 P1 P2 f1 f2 lo (hi+g1) g2 B2 -> link mg m2 P P2 fr f2 lo hi (g1+g2) (fun T=>B1 (B2 T)).
Proof.
 intros A B q s Q H. destruct (A q s Q H) as (o1 & l1 & e1 & q1 & R1 & M1 & W1 & D1). destruct (B q1 e1 ltac:(lia) M1) as (o2 & l2 & e2 & q2 & R2 & M2 & W2 & D2).
 exists (fun x:side=>o1 (o2 x)),(l1+l2),e2,q2. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ R1 R2)|]. split;[exact M2|]. split;[lia|]. intro T. rewrite D1,D2. reflexivity.
Qed.
Lemma link_none mg P f lo hi : link mg mg P P f f lo hi 0 (fun T=>T).
Proof. intros q s Q H. do 2 eexists. exists s,q. split;[exact (lin3f79_base.vtrainC_okL [] s s eq_refl)|]. split;[exact H|]. split;[lia|reflexivity]. Qed.
Lemma link_grow mg m1 P P1 fr f1 lo hi g g' B : g<=g' -> link mg m1 P P1 fr f1 lo hi g B -> link mg m1 P P1 fr f1 lo hi g' B.
Proof. intros G A q s Q H. destruct (A q s Q H) as (o & l & e & q1 & R1 & M1 & W1 & D1). exists o,l,e,q1. split;[exact R1|]. split;[exact M1|]. split;[lia|exact D1]. Qed.
Lemma link_rows mg P fr lo hi ws fo : lin3xs6_z_v23_rowt.rowsLink4 mg P fr lo hi ws fo -> link mg (lin3f27_fold.rowsMg mg ws) P (lin3f27_fold.liftP (length ws) P) fr fo lo hi (rowsGrow ws) (lin3f27_fold.rowsRuns ws).
Proof. intros (_ & A). exact A. Qed.
Section Even.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Hypothesis Ev : lin3xu0_walk.evenRow d r x m.
Lemma saved_last : lin3e716_iter.savedCount d r (S x) (x/2) (m-S x)=wideMarker d r (m-1).
Proof. clear K J. destruct Ev as (_ & Jm & _). destruct (m-S x) as [|t] eqn:Et;[lia|]. cbn [lin3e716_iter.savedCount]. f_equal. lia. Qed.
Theorem even_walk S0 f gr Rm mg fr lo hi : slot0 gr Rm P mg f S0 -> rOK mg -> 64<=lo -> Z.to_nat (mg-536870912)+(Pnx P+37)<=lo+(m-S x)*(P+3) -> hi+(m-S x)*(P+3)+x/2+2+Rm<=limit P ->
 link mg (mg+1) P (Pnx P) fr f lo hi ((m-S x)*(P+3)+x/2+1+gr) (lin3xx7_law.lawRow k j m S0).
Proof.
 intros Rd R0 L64 Lo Hi y s Q H. pose proof saved_last as Sv. pose proof Ev as Ev0. assert (Lr:x<m) by (destruct Ev as (_ & ? & _);lia). assert (X12:12<=x) by (destruct Ev as (_ & _ & ? & _);lia).
 pose proof (lin3xw1_row.even_keep k j K J Lr Ev) as Kp. pose proof (lin3xw1_row.even_half k j K J Lr Ev) as Wx.
 pose proof (lin3ya2_lean.row_clear k j (S x) K J ltac:(lia) ltac:(lia)) as Cl.
 pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_wide k j K J) as Wd. pose proof (lin3xu0_row.row_rapid k j K J) as Rp.
 pose proof (lin3xd7_spent.half_evenS x (proj1 Ev)) as Half. destruct Ev as (_ & Jm & _ & _ & _ & _ & _ & Last).
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 assert (F0:lin3e725_tag.pricesFit d r (S x) (S x/2)) by (rewrite Half,<-Wx;exact (lin3e725_tag.emitted_tags d r x Pl)).
 pose proof (lin3x04_lowrow.guards_first d r (S x) (m-S x) Pl Rp F0 Kp) as Gd. rewrite Half in Gd.
 assert (Tg:lin3e725_tag.pricesFit d r m (wideMarker d r (m-1))) by (pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg;replace (S (m-1)) with m in Tg by lia;exact Tg).
 set (c:=wideMarker d r (m-1)) in *.
 assert (Cm:2*c<=m) by (pose proof (lin3w11_size.wide_half d r (m-1));pose proof (Nat.Div0.mul_div_le (m-1) 2);unfold c;lia).
 pose proof (Nat.div_mod_eq x 2) as X2. pose proof (Nat.mod_upper_bound x 2 ltac:(lia)) as X2'. assert (L:128<=P) by lia. assert (R1:(1<=mg)%Z) by (unfold lin3xs6_z_f10_guard.rOK in R0;lia).
 destruct Tg as [Len Tg]. assert (Pr:m-S x<=(m-S x)*(P+3)) by (rewrite <-(Nat.mul_1_r (m-S x)) at 1;apply Nat.mul_le_mono_l;lia). set (pr:=(m-S x)*(P+3)) in *.
 destruct (lin3xs6_z_f27_link.gaps_front mg P fr _ y s R1 L Tg ltac:(lia) ltac:(rewrite Len;lia) H) as (e1 & E1 & M1). rewrite Len in M1. pose proof (lin3f27_link.gapAdj_le fr c) as Adj.
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 set (b:=match fr with F1=>true | _=>false end).
 assert (M1':lin3xs6_z_f17_row.rowAt mg P b (y+c-lin3f27_link.gapAdj fr c) 3 e1).
 { unfold b. destruct c as [|c0];[lia|]. unfold lin3xs6_z_f27_link.frontAt in M1. destruct fr;exact M1. }
 destruct (lin3xs6_z_f80_f26_generic.row_rewind_c d r (S x) L (lin3xu0_row.row_lined k j K J) Hp Hm He mg (S x) (x/2) (m-S x) R1 (le_n _) Gd b (y+c-lin3f27_link.gapAdj fr c) e1 ltac:(lia)
   ltac:(fold pr;rewrite Sv;destruct b;lia) M1') as (o2 & l2 & e2 & w & Run2 & M2 & Sz & D2).
 fold pr in Sz. rewrite Sv in Sz. destruct (m-S x) as [|t] eqn:Et;[lia|]. cbn iota in M2,Sz.
 assert (W:y+pr+x/2-1<=w<=y+pr+x/2+1) by (destruct b;lia). clear Sz.
 destruct (Rd w e2 ltac:(lia) ltac:(lia) M2) as (o3 & l3 & e3 & Run3 & M3 & D3).
 do 2 eexists. exists e3,(w+gr).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[exact M3|]. split;[lia|].
 intro T. unfold lin3xx7_law.lawRow,lin3e766_roll.afterPasses. rewrite Et,Sv,lin3e20_zone.trailRuns_den,lin3e331_unit.markers,D2,D3. reflexivity.
Qed.
End Even.
Section Links.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Theorem carry_link mg fr lo hi : Fact k j Carry -> rOK mg -> Z.to_nat (mg-536870912)+(Pnx P+37)<=lo -> hi+rowsGrow [rowV k j false Carry]+4<=limit P ->
 link mg (mg+1) P (Pnx P) fr FE lo hi (rowsGrow [rowV k j false Carry]) (lin3f27_fold.rowsRuns [rowV k j false Carry]).
Proof.
 intros (Ev & M4 & C5 & _) R0 Lo Hi. assert (Lr:x<m) by (destruct Ev as (_ & ? & _);lia). pose proof (lin3xd7_spent.half_evenS x (proj1 Ev)) as Half.
 pose proof (lin3xu0_walk.bare_slot k j m K J Lr Ev M4 C5) as Bs. unfold lin3xu0_walk.bareSlot,lin3f34_rows.extraFields in Bs. cbv zeta in Bs. cbn [lin3i42_link.botOKG] in Bs. destruct Bs as (Bg0 & _).
 pose proof (lin3xu0_row.row_wide k j K J) as Wd.
 assert (G:rowsGrow [rowV k j false Carry]=wideMarker d r (m-1)+(m-S x)*(P+3)+x/2+3*P+10).
 { unfold rowV,lim. cbv zeta. cbn [lin3f27_fold.rowsGrow]. unfold lin3f27_link.rowGrow. rewrite Half,(saved_last k j Ev). lia. }
 rewrite G in *.
 assert (Rd:slot0 1 1 P mg FE (lin3e729_slots.slotRuns P (lin3xu0_walk.bareSlot k j))).
 { intros w e2 Lw Hw M2.
   pose proof (lin3xs6_z_f23_read.lift_any mg (lin3e93_sweep.p4 P) (Pnx P) lin3e93_sweep.KE 0 w 3 e2 R0 ltac:(apply lin3f27_link.p4_nonneg) ltac:(lia) M2) as M3.
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as LM.
   destruct (lin3xs6_z_f27_link.gaps_front (mg+1) (Pnx P) FE [_] w e2 ltac:(unfold lin3xs6_z_f10_guard.rOK in R0;lia) ltac:(unfold Pnx;lia) (Forall_cons _ Bg0 (Forall_nil _)) ltac:(unfold Pnx in Lw;lia) ltac:(cbn [length];lia) M3) as (e3 & E3 & M5).
   cbn [length lin3f27_link.afterGaps lin3f27_link.gapAdj] in M5. rewrite Nat.sub_0_r in M5.
   do 2 eexists. exists e3. split;[exact (lin3f79_base.vtrainC_okL _ _ _ E3)|]. split;[exact M5|].
   intro T. unfold lin3xu0_walk.bareSlot,lin3f34_rows.extraFields,lin3e729_slots.slotRuns. cbv zeta. rewrite lin3e20_zone.trailRuns_den. reflexivity. }
 pose proof (even_walk k j K J Ev _ FE 1 1 mg fr lo hi Rd R0 ltac:(unfold Pnx in Lo;lia) ltac:(pose proof (Nat.le_0_l ((m-S x)*(P+3)));lia) ltac:(lia)) as W. refine (link_grow _ _ _ _ _ _ _ _ _ _ _ _ _);[|intros q s Q H;destruct (W q s Q H) as (o & l & e & q' & A1 & A2 & A3 & A4);exists o,l,e,q';split;[exact A1|split;[exact A2|split;[exact A3|]]]];[lia|].
 intro T. rewrite <-A4. unfold lin3xx7_law.lawRow,rowV,lim. cbv zeta. cbn [lin3f27_fold.rowsRuns]. unfold lin3f27_link.rowRuns. rewrite Half. reflexivity.
Qed.
Theorem law_link S0 f gr mg fr lo hi : lin3xu0_walk.evenRow d r x m -> gr<=4*P+13 -> slot0 gr (4*P+13) P mg f S0 -> rOK mg -> 64<=lo -> Z.to_nat (mg-536870912)+(Pnx P+37)<=lo+(m-S x)*(P+3) -> hi+rowGrow d r x m+4<=limit P ->
 link mg (mg+1) P (Pnx P) fr f lo hi (rowGrow d r x m) (lin3xx7_law.lawRow k j m S0).
Proof.
 intros Ev Gr Rd R0 L64 Lo Hi. pose proof Ev as (_ & Jm & _ & _ & _ & _ & _ & Last).
 assert (G:rowGrow d r x m=wideMarker d r (m-1)+(m-S x)*(P+3)+x/2+4*P+13).
 { unfold lin3f27_link.rowGrow. assert (E:m-x=S (m-S x)) by lia. rewrite E. cbn [lin3e716_iter.savedCount]. replace (x+(m-S x)) with (m-1) by lia. rewrite Nat.mul_succ_l. lia. }
 rewrite G in *. refine (link_grow _ _ _ _ _ _ _ _ _ _ _ _ (even_walk k j K J Ev S0 f gr (4*P+13) mg fr lo hi Rd R0 L64 Lo _));lia.
Qed.
Theorem lean_link mg fr lo hi : lin3xv4_state.LeanF k j -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+37)<=lo -> hi+rowGrow d r x m+4<=limit P ->
 link mg (mg+1) P (Pnx P) fr (lin3xv4_link.leanFront x) lo hi (rowGrow d r x m) (lin3xv4_visit.leanRow d r x m).
Proof.
 intros Lf R0 R1 Lo Hi q s Q H. assert (Last:0<wideMarker d r (m-1)) by (unfold lin3xv4_state.LeanF in Lf;cbv zeta in Lf;tauto).
 pose proof (lin3xu0_row.row_wide k j K J) as Wd.
 exact (lin3ya4_lean0.lean_read d r x m (S j) (lin3xv4_state.lean_date k j K J m Lf (le_n _) Last) mg fr q s R0 R1 ltac:(unfold Pnx in Lo;lia) ltac:(pose proof (Nat.le_0_l ((m-S x)*(P+3)));unfold Pnx in *;generalize dependent ((m-S x)*(P+3));intros;lia) ltac:(lia) H).
Qed.
End Links.

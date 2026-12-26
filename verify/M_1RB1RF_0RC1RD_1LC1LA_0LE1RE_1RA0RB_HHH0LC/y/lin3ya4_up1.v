(* lin3ya4_up1, by hand (stage lin3ya4): THE CHILD READS A ROW WHOSE DEADLINE IS RAISED BY ONE, IN ANY UNPAID STATE, any row index.
   turns_from  : lin3ya4_again0.turns_raised with the first date u and its first count h free (there S x and x/2).   slot_reads : any slot of lin3w24_slot.slotOK after the turns.
   up_lean, up_spent, up_odd, up_wide, up_tied : the links (lin3xy6_walk.link), entry front FE or F1 (any but FV), exit front the one of the unraised row; growth lin3xy6_rows.room k j true.
   (up_paid : the text of lin3ya4_car1.raised_link.)   up_law : a row with a law whose slot the child reads (lin3xy6_rows.childRead).
   The tied row takes date = its deadline with the numbers of lin3xz2_row (tie_ready) and lin3xz2_num (tie_pays), index >= 2.   No level cap, no width, no test. *)
From L3 Require lin3ya4_car1 lin3ya4_lean0 lin3ya2_lean lin3xy0_row lin3xw1_row lin3xs6_z_xf5_read lin3x92_cap lin3x92_scan lin3e695_edge lin3e716_turn lin3x04_lowrow lin3exv_edge lin3xs6_z_f17_row lin3xs6_z_f27_link lin3xs6_z_f80_f26_generic lin3f26_generic lin3xv4_link lin3ya8_z_xv4_link lin3xv4_visit lin3xv4_state lin3e331_unit lin3e729_slots lin3e766_roll lin3f56_lean lin3e725_tag lin3f27_link lin3f27_fold lin3e714_train lin3e716_iter lin3xd7_spent lin3xs6_z_f10_guard lin3f58_keep lin3i49_form lin3e665_align lin3e695_turn lin3w11_size.
From L3 Require lin3xv6_cover lin3e663_drift lin3i17_zone lin3xy6_walk lin3xy6_rows lin3xx7_law lin3w36_row lin3xs6_z_w36_row lin3xs6_z_w07_rowp lin3xs6_z_w24_slot lin3w24_slot lin3xt0_kvis lin3ya8_z_xt0_krow lin3xe2_row lin3xz2_row lin3v23_rowt lin3xu0_walk lin3xu0_level lin3xy4_gate lin3ya4_wide0 lin3f59_rows.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e570_row lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 valueAt wideMarker tollL lin3e594_prefix.passGaps lin3e729_caller.returnFields rowPrice.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FE := lin3f27_link.FE.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation limit := lin3e714_train.limit.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation frontAt := lin3xs6_z_f27_link.frontAt.
Local Notation rowAt := lin3xs6_z_f17_row.rowAt.
Local Notation row_guards := lin3f26_generic.row_guards.
Local Notation link := lin3xy6_walk.link.
Local Notation room := lin3xy6_rows.room.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation botMg := lin3f27_link.botMg.
Local Notation botFront := lin3f27_link.botFront.
Local Notation rowRuns := lin3f27_link.rowRuns.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation kidF := lin3xw1_row.kidF.
Local Notation slotOK := lin3w24_slot.slotOK.
Definition frontB (fb:bool) : lin3f27_link.front := if fb then lin3f27_link.F1 else FE.
Lemma rowAt_front mg P fb q s : rowAt mg P fb q 3 s -> frontAt mg P (frontB fb) q s.
Proof. destruct fb;intro H;exact H. Qed.
Lemma front_rowAt mg P f q s : f<>lin3f27_link.FV -> frontAt mg P f q s -> exists fb,f=frontB fb /\ rowAt mg P fb q 3 s.
Proof. intros N H. destruct f;first [exfalso;exact (N eq_refl)|exists true;exact (conj eq_refl H)|exists false;exact (conj eq_refl H)]. Qed.
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Section First.
Variables u h : nat.
Hypothesis Uh : 2*h<=u.
Variable fb : bool.
Local Notation fr := (frontB fb).
Theorem turns_from mg q s : 12<=u -> u<m -> lin3f56_lean.clearOK d r (u) -> lin3e716_turn.digitOK d r m -> row_guards d r (u) h (m-u) ->
 ((valueAt d r m 0<=lin3e9_unit.AP P)%Z /\ row_guards d r (u) h (S m-u) \/ lin3exv_edge.spentMark d r m) ->
 rOK mg -> 64<=q -> q+(S m-u)*(P+3)+m+7<=limit P -> rowAt mg P fb q 3 s ->
 exists o l e w,lin3f79_base.StepOKL s o l e /\ rowAt mg P false w 3 e /\ q+(S m-u)*(P+3)+h<=w+1 /\ w<=q+(S m-u)*(P+3)+h+1 /\
  forall T,den (lin3e766_roll.afterPasses d r (u) h (S m) T) 0inf=o (den T 0inf).
Proof.
 intros X12 Jm Cl Dg Gd Two R0 Q Lim H.
 pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_wide k j K J) as Wd. pose proof (lin3xu0_row.row_rapid k j K J) as Rp. pose proof (lin3xu0_row.row_lined k j K J) as Li.
 destruct (lin3f56_lean.lean_triple d r (u) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He). assert (L:128<=P) by lia. assert (R1:(1<=mg)%Z) by (unfold lin3xs6_z_f10_guard.rOK in R0;lia).
 pose proof Uh as X2.
 assert (Wm:forall v,2*wideMarker d r v<=v) by (intro v;pose proof (lin3w11_size.wide_half d r v);pose proof (Nat.Div0.mul_div_le v 2);lia).

 assert (Et:exists a,m-u=S a /\ S m-u=S (S a)) by (exists (m-u-1);lia). destruct Et as (a & E1 & E3).
 unfold lin3e766_roll.afterPasses. rewrite E1 in Gd. rewrite E3 in *.
 destruct Two as [(Sv & G2)|Sp].
 - assert (Sc:savedCount d r (u) h (S (S a))=wideMarker d r m) by (cbn [lin3e716_iter.savedCount];f_equal;lia). rewrite Sc.
   destruct (lin3e725_tag.emitted_tags d r m Pl) as (Len & Tg). pose proof (Wm m) as W. set (c:=wideMarker d r m) in *.
   assert (C0:0<c) by (unfold c;apply (saved_pos k j m K J ltac:(lia) Sv)).
   destruct (lin3xs6_z_f27_link.gaps_front mg P fr _ q s R1 L Tg Q ltac:(rewrite Len;lia) (rowAt_front _ _ _ _ _ H)) as (e1 & R & M1). rewrite Len in M1. pose proof (lin3f27_link.gapAdj_le fr c) as Adj.
   assert (M1':rowAt mg P fb (q+c-lin3f27_link.gapAdj fr c) 3 e1) by (destruct c as [|c0];[lia|];destruct fb;exact M1). assert (Fz:lin3f27_link.gapAdj fr c=0) by (destruct fb;reflexivity). rewrite Fz in *.
   destruct (lin3xs6_z_f80_f26_generic.row_rewind_c d r (u) L Li Hp Hm He mg (u) h (S (S a)) R1 (le_n _) G2 fb (q+c-0) e1 ltac:(lia) ltac:(rewrite Sc;destruct fb;lia) M1') as (o2 & l2 & e2 & w & Run2 & M2 & Sz & D2).
   rewrite Sc in Sz. do 2 eexists. exists e2,w. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ R) Run2)|]. split;[exact M2|]. split;[destruct fb;lia|]. split;[destruct fb;lia|].
   intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers,D2. reflexivity.
 - pose proof (lin3xy0_row.two_before k j K J ltac:(lia) Sp) as Tw. destruct Sp as (Ov & C64 & _).
   assert (W0:wideMarker d r m=0) by exact (lin3x92_cap.marker_gone d r m Ov).
   assert (S0:savedCount d r (u) h (S (S a))=0) by (cbn [lin3e716_iter.savedCount];replace (u+S a) with m by lia;exact W0). rewrite S0.
   assert (S1:savedCount d r (u) h (S a)=wideMarker d r (m-1)) by (cbn [lin3e716_iter.savedCount];f_equal;lia).
   pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. pose proof (Wm (m-1)) as W. set (c:=wideMarker d r (m-1)) in *.
   rewrite (Nat.mul_succ_l (S a)) in *.
   destruct (lin3xs6_z_xf5_read.gone_zeroL d r (u) mg fb m c q 3 s R1 L Li Hm He ltac:(lia) W0 Tw Tg Dg Q ltac:(lia) Ov
    (fun T0=>lin3x92_scan.zero_fee d r (u) m (q+P+1) Pl Cl ltac:(lia) ltac:(lia) ltac:(lia) W0 T0 ltac:(rewrite lin3e93_sweep.p4_eq;pose proof (lin3xy0_row.toll_pos k j K J);assert (0<4^Z.of_nat P)%Z by (apply Z.pow_pos_nonneg;lia);lia)) H) as (o1 & l1 & e1 & Run1 & M1 & D1).
   cbn iota in M1.
   destruct (lin3xs6_z_f80_f26_generic.row_rewind_c d r (u) L Li Hp Hm He mg (u) h (S a) R1 (le_n _) Gd false (q+P+3+c+(if fb then 1 else 0)) e1 ltac:(lia) ltac:(rewrite S1;destruct fb;lia) M1) as (o2 & l2 & e2 & w & Run2 & M2 & Sz & D2).
   rewrite S1 in Sz. do 2 eexists. exists e2,w. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M2|]. split;[destruct fb;lia|]. split;[destruct fb;lia|].
   intro T. change (lin3e594_prefix.passGaps d r (S m) 0) with (@nil N). cbn [lin3e20_zone.trailRuns].
   change (lin3e716_iter.rearAfter d r (u) h (S (S a)) T) with (lin3e716_rear.putRear d r (u+S a) (savedCount d r (u) h (S a)) (lin3e716_iter.rearAfter d r (u) h (S a) T)).
   rewrite S1. replace (u+S a) with m by lia. rewrite D1,D2. reflexivity.
Qed.
End First.
(* a slot after the turns *)
Lemma slot_reads mg v w s : rOK mg -> rOK (mg+2) -> slotOK P v -> Z.to_nat (mg-536870912)+(Pnx P+36)<=w -> w+3*P+12<=limit P -> rowAt mg P false w 3 s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+botMg v) (Pnx P) (botFront FE v) y e /\ w<=y<=w+3*P+9 /\ forall T,den (lin3e729_slots.slotRuns P v T) 0inf=o (den T 0inf).
Proof. intros R0 R2 Sl Lo Hi H. pose proof (lin3xu0_row.row_wide k j K J) as Wd. exact (lin3xs6_z_w24_slot.slot_from_E mg P v w s R0 R2 ltac:(lia) Sl Lo Hi H). Qed.
(* the shape of every raised row but the tied one: turns from the first date u, then a slot *)
Theorem up_slot u v f mg lo hi : f<>lin3f27_link.FV -> 12<=u -> u<m -> x<=u<=S x -> lin3f56_lean.clearOK d r u -> lin3e716_turn.digitOK d r m -> row_guards d r u (u/2) (m-u) ->
 ((valueAt d r m 0<=lin3e9_unit.AP P)%Z /\ row_guards d r u (u/2) (S m-u) \/ lin3exv_edge.spentMark d r m) -> slotOK P v ->
 (1<=mg)%Z -> 64<=lo -> Z.to_nat (mg+2-536870912)+(Pnx P+37)<=lo -> hi+room k j true+4<=limit P ->
 exists mg',(mg+1<=mg'<=mg+2)%Z /\ link mg mg' P (Pnx P) f (botFront FE v) lo hi (room k j true) (rowRuns d r u (S m) v).
Proof.
 intros Nf U12 Um Ux Cl Dg Gd Two Sl M1 L64 Lo Hi. pose proof (lin3xu0_row.row_wide k j K J) as Wd. assert (R0:rOK mg) by (unfold lin3xs6_z_f10_guard.rOK;lia). assert (R2:rOK (mg+2)) by (unfold lin3xs6_z_f10_guard.rOK;lia).
 assert (Gr:(S m-u)*(P+3)+u/2+3*P+13<=room k j true+4 /\ (S m-u)*(P+3)+m+7<=room k j true+4 /\ (S m-u)*(P+3)+u/2+3*P+10<=room k j true).
 { unfold room,lin3xy6_rows.room,lin3xu0_level.cost,lin3f27_link.rowGrow. pose proof (Nat.Div0.mul_div_le u 2). destruct (Nat.eq_dec u x) as [E|N].
   - rewrite E in *. replace (S m-x) with (S (m-x)) by lia. rewrite (Nat.mul_succ_l (m-x)). lia.
   - assert (E:u=S x) by lia. rewrite E in *. replace (S m-S x) with (m-x) by lia. pose proof (Nat.div_mod_eq x 2). pose proof (Nat.mod_upper_bound x 2 ltac:(lia)). lia. }
 destruct Gr as (G1 & G2 & G3). exists (mg+botMg v)%Z. split;[pose proof (lin3f27_fold.botMg_bound v);lia|].
 intros q s Q H0. destruct (front_rowAt _ _ _ _ _ Nf H0) as (fb & _ & H). assert (Pr:P+3<=(S m-u)*(P+3)) by (rewrite <-(Nat.mul_1_l (P+3)) at 1;apply Nat.mul_le_mono_r;lia).
 destruct (turns_from u (u/2) (Nat.Div0.mul_div_le u 2) fb mg q s U12 Um Cl Dg Gd Two R0 ltac:(lia) ltac:(lia) H) as (o1 & l1 & e1 & w & Run1 & A1 & W1 & W2 & D1).
 pose proof (Nat.Div0.mul_div_le u 2) as Hu.
 destruct (slot_reads mg v w e1 R0 R2 Sl ltac:(lia) ltac:(lia) A1) as (o2 & l2 & e2 & y & Run2 & A2 & W3 & D2).
 do 3 eexists. exists y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact A2|]. split;[lia|].
 intro T. unfold lin3f27_link.rowRuns. rewrite D1,D2. reflexivity.
Qed.
(* UNPAID EVEN ROWS: the facts of the turns from S x *)
Lemma even_turns : lin3xu0_walk.evenRow d r x m -> raisedOK k j -> 12<=S x /\ S x<m /\ lin3f56_lean.clearOK d r (S x) /\ lin3e716_turn.digitOK d r m /\ row_guards d r (S x) (S x/2) (m-S x) /\
 ((valueAt d r m 0<=lin3e9_unit.AP P)%Z /\ row_guards d r (S x) (S x/2) (S m-S x) \/ lin3exv_edge.spentMark d r m).
Proof.
 intros Ev Rs. assert (Q0:x<m /\ 12<=x) by (destruct Ev as (_ & Jm & X12 & _);lia). destruct Q0 as (Lr & X0).
 pose proof (lin3xw1_row.even_half k j K J Lr Ev) as Wx. pose proof (lin3ya2_lean.row_clear k j (S x) K J ltac:(lia) ltac:(lia)) as Cl.
 pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_rapid k j K J) as Rp.
 pose proof (lin3xd7_spent.half_evenS x (proj1 Ev)) as Half.
 destruct (lin3xu0_row.row_ready k j K J Lr) as (V & Li & _ & Du & _ & Mk).
 assert (Mk1:lin3e695_turn.markedFrom d r (S x)) by (intros a i Ha Hi;apply Mk;[lia|rewrite <-Half;exact Hi]).
 assert (Du1:lin3e665_align.durable d r (S x)) by (intros a i Ha Hi;apply Du;[lia|rewrite <-Half;exact Hi]).
 pose proof Ev as (E0 & Jm & X12 & Cap & Tl & Toll & H0 & Last).
 pose proof (proj2 (lin3e695_edge.first_iff d r (S x) V Rp) Toll) as Fi. pose proof (lin3e695_edge.forced_fit d r (S x) Rp Fi) as Fo.
 assert (F0:lin3e725_tag.pricesFit d r (S x) (x/2)) by (rewrite <-Wx;exact (lin3e725_tag.emitted_tags d r x Pl)). rewrite <-Half in F0.
 assert (Gg:forall h1,S x<h1 -> 0<wideMarker d r (h1-1) -> row_guards d r (S x) (S x/2) (h1-S x)).
 { intros h1 L1 L2. apply (lin3x04_lowrow.guards_first d r (S x) (h1-S x) Pl Rp F0).
   split;[exists (S j);exact Li|]. split;[exact Du1|]. split;[exact Fi|]. split;[exact Fo|]. split;[exact Mk1|].
   refine (lin3f58_keep.markers_from_last d r (S x) (h1-S x) (S j) V Li (lin3i49_form.retreat_two (S j)) Fo H0 _). intros _. replace (S x+(h1-S x)-1) with (h1-1) by lia. exact L2. }
 split;[lia|]. split;[exact Jm|]. split;[exact Cl|]. split;[exact (lin3e716_turn.digits_from d r (S j) (S x) V Li Mk1 Fo m ltac:(lia))|]. split;[exact (Gg m Jm Last)|].
 destruct Rs as [Sv|Sp];[left|right;exact Sp]. split;[exact Sv|]. apply (Gg (S m) ltac:(lia)). replace (S m-1) with m by lia. exact (saved_pos k j m K J ltac:(lia) Sv).
Qed.
Definition UpLink (nx:lin3f27_link.front) (B:list run->list run) : Prop := forall f mg lo hi,f<>lin3f27_link.FV -> (1<=mg)%Z -> 64<=lo -> Z.to_nat (mg+2-536870912)+(Pnx P+37)<=lo -> hi+room k j true+4<=limit P ->
 exists mg',(mg+1<=mg'<=mg+2)%Z /\ link mg mg' P (Pnx P) f nx lo hi (room k j true) B.
Theorem up_spent : Fact k j Spent -> raisedOK k j -> UpLink F1 (rowsRuns [rowV k j true Spent]).
Proof.
 intros F Rs f mg lo hi Nf M1 L64 Lo Hi. cbn [Fact] in F. cbv zeta in F. destruct F as (Ev & M4 & _). destruct (even_turns Ev Rs) as (U12 & Um & Cl & Dg & Gd & Two).
 pose proof (lin3xw1_row.spent_bottom k j K J ltac:(lia) Ev M4) as Sb.
 exact (up_slot (S x) _ f mg lo hi Nf U12 Um ltac:(lia) Cl Dg Gd Two (or_introl Sb) M1 L64 Lo Hi).
Qed.
Theorem up_odd : 12<=x -> Fact k j Odd -> raisedOK k j -> UpLink (if x mod 4=?1 then FV else F1) (rowsRuns [rowV k j true Odd]).
Proof.
 intros X12 F Rs f mg lo hi Nf M1 L64 Lo Hi. cbn [Fact] in F. cbv zeta in F. destruct F as (G & O).
 pose proof (lin3xe2_row.ready_durable d r x m (S j) G O) as Du. pose proof G as (R & A & M & Lm & Rp & Ln & Mk & Hr & X9 & Fu & Cl). pose proof O as (Od & Jm & Cap & Ch & Toll & H0 & Last).
 assert (Kp:forall h1,S x<h1 -> 0<wideMarker d r (h1-1) -> lin3f57_rear.shortKeep d r (S x) (h1-S x) /\ row_guards d r (S x) (S x/2) (h1-S x) /\ savedCount d r (S x) (S x/2) (h1-S x)=wideMarker d r (h1-1)) by (intros h1 L1 L2;eapply lin3w36_row.low_keep;eassumption).
 destruct (Kp m Jm Last) as ((_ & _ & _ & Fo & Mk1 & _) & Gd & _).
 assert (R0:rOK mg) by (unfold lin3xs6_z_f10_guard.rOK;lia). assert (R2:rOK (mg+2)) by (unfold lin3xs6_z_f10_guard.rOK;lia).
 assert (Room:rowGrow d r (S x) m<=rowGrow d r x m) by (apply (lin3xu0_level.step_grow d r x m Jm)).
 assert (Hi1:hi+rowGrow d r (S x) m+3<=limit P) by (unfold room,lin3xy6_rows.room in Hi;lia).
 assert (Sg:lin3xs6_z_w07_rowp.rowGuard3 mg d r (S x) m (lin3w36_row.crossOf d r x) FE lo hi) by (eapply lin3xs6_z_w36_row.cross_guard;try eassumption;lia).
 assert (Et:exists t,m-S x=S t) by (exists (m-S x-1);lia). destruct Et as (t & Et).
 assert (Sl:slotOK P (lin3w36_row.crossOf d r x)).
 { destruct Sg as [Sg|Sg].
   - unfold lin3xs6_z_f55_rows.rowGuard2 in Sg. cbv zeta in Sg. rewrite Et in Sg. left. destruct Sg as (_ & _ & _ & _ & _ & _ & _ & _ & Bg & _). exact Bg.
   - unfold lin3xs6_z_w07_rowp.rowGuardP in Sg. cbv zeta in Sg. right. destruct Sg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pr & _). exact Pr. }
 assert (Fr:botFront FE (lin3w36_row.crossOf d r x)=(if x mod 4=?1 then FV else F1)).
 { assert (Q:lin3f27_link.rowFront d r (S x) m (lin3w36_row.crossOf d r x) FE=(if x mod 4=?1 then FV else F1)) by (eapply lin3w36_row.cross_front;eassumption). unfold lin3f27_link.rowFront in Q. rewrite Et in Q. exact Q. }
 rewrite <-Fr. apply (up_slot (S x) _ f mg lo hi Nf ltac:(lia) Jm ltac:(lia) Cl (lin3e716_turn.digits_from d r (S j) (S x) (proj1 A) Lm Mk1 Fo m ltac:(lia)) Gd);[|exact Sl|exact M1|exact L64|exact Lo|exact Hi].
 destruct Rs as [Sv|Sp];[left|right;exact Sp]. split;[exact Sv|]. apply (Kp (S m) ltac:(lia)). replace (S m-1) with m by lia. exact (saved_pos k j m K J ltac:(lia) Sv).
Qed.
Theorem up_lean : lin3xv4_state.LeanF k j -> raisedOK k j -> UpLink (lin3xv4_link.leanFront x) (lin3xv4_state.erowB k j true lin3xv4_state.Lean).
Proof.
 intros Lf Rs f0 mg lo hi Nf M1 L64 Lo Hi. exists (mg+1)%Z. split;[lia|]. intros q s Q St0. destruct (front_rowAt _ _ _ _ _ Nf St0) as (fb & _ & St). assert (R0:rOK mg) by (unfold lin3xs6_z_f10_guard.rOK;lia). assert (R1:rOK (mg+1)) by (unfold lin3xs6_z_f10_guard.rOK;lia).
 assert (F2:S x<m /\ 0<wideMarker d r (m-1)) by (clear -Lf;unfold lin3xv4_state.LeanF in Lf;cbv zeta in Lf;tauto). destruct F2 as (Jm & Last).
 pose proof (lin3xv4_state.lean_date k j K J m Lf (le_n _) Last) as H.
 pose proof (lin3ya8_z_xv4_link.band _ _ _ _ _ H) as (By & _).
 pose proof H as (R & Pl & _ & Rd & _ & X12 & _ & _ & Hb & _ & _ & _ & Cl). pose proof (proj1 (proj1 R)) as Big.
 pose proof (Nat.Div0.mul_div_le x 2) as X2. unfold room,lin3xy6_rows.room,lin3xu0_level.cost,lin3f27_link.rowGrow in *.
 assert (Pr:P+3<=(m-x)*(P+3)) by (rewrite <-(Nat.mul_1_l (P+3)) at 1;apply Nat.mul_le_mono_r;lia).
 destruct (turns_from (S x) (x/2) ltac:(lia) fb mg q s ltac:(lia) Jm Cl (lin3xy0_row.digits_at k j K J ltac:(lia) By) (lin3ya4_lean0.lean_guards d r x m (S j) H)) as (o1 & l1 & e1 & w & Run1 & A1 & W1 & W2 & D1);
  [|exact R0|lia|replace (S m-S x) with (m-x) by lia;lia|exact St|].
 { destruct Rs as [Sv|Sp];[left|right;exact Sp]. split;[exact Sv|].
   apply (lin3ya4_lean0.lean_guards d r x (S m) (S j)). apply (lin3xv4_state.lean_date k j K J (S m) Lf ltac:(lia)). replace (S m-1) with m by lia. exact (saved_pos k j m K J ltac:(lia) Sv). }
 replace (S m-S x) with (m-x) in W1,W2 by lia.
 pose proof (lin3ya8_z_xv4_link.slot_ok d r x m _ H) as Sl. destruct (lin3ya8_z_xv4_link.drop_nums d r x m _ H) as (N3 & N4). cbv zeta in N3,N4.
 unfold lin3xv4_state.erowB,lim,lin3xv4_visit.leanRow,lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[jj G] sa] sb]. destruct Sl as (Gg & Rs' & Ff).
 destruct (lin3ya4_lean0.lean_slot P _ (rowPrice d r x) G Big (lin3ya8_z_xv4_link.low_band d r x m _ H) Hb N3 N4 Gg mg sa sb w e1 R0 R1 Rs' ltac:(lia) ltac:(lia) A1) as (o3 & l3 & e & y & Run3 & M3 & Wy & D3).
 do 3 eexists. exists y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run3)|]. split;[rewrite <-Ff;exact M3|]. split;[lia|]. intro T. etransitivity;[exact (D1 _)|]. rewrite D3. reflexivity.
Qed.
Theorem up_law S0 f : lin3xu0_walk.evenRow d r x m -> lin3xy6_rows.childRead k j S0 f -> raisedOK k j -> UpLink f (lin3xx7_law.lawRow k j (S m) S0).
Proof.
 intros Ev Cr Rs f0 mg lo hi Nf M1 L64 Lo Hi. exists (mg+1)%Z. split;[lia|]. assert (R0:rOK mg) by (unfold lin3xs6_z_f10_guard.rOK;lia). assert (R1:rOK (mg+1)) by (unfold lin3xs6_z_f10_guard.rOK;lia).
 destruct (even_turns Ev Rs) as (U12 & Um & Cl & Dg & Gd & Two). destruct (Cr mg R0 R1) as (gr & Gr & Rd). pose proof (lin3xd7_spent.half_evenS x (proj1 Ev)) as Half.
 unfold room,lin3xy6_rows.room,lin3xu0_level.cost,lin3f27_link.rowGrow in *. pose proof (Nat.Div0.mul_div_le x 2) as X2.
 intros q s Q H0. destruct (front_rowAt _ _ _ _ _ Nf H0) as (fb & _ & H). destruct (turns_from (S x) (S x/2) (Nat.Div0.mul_div_le (S x) 2) fb mg q s U12 Um Cl Dg Gd Two R0 ltac:(lia) ltac:(replace (S m-S x) with (m-x) by lia;lia) H) as (o1 & l1 & e1 & w & Run1 & A1 & W1 & W2 & D1).
 replace (S m-S x) with (m-x) in W1,W2 by lia. rewrite Half in W1,W2,D1. assert (Pr:P+3<=(m-x)*(P+3)) by (rewrite <-(Nat.mul_1_l (P+3)) at 1;apply Nat.mul_le_mono_r;lia).
 destruct (Rd w e1 ltac:(lia) ltac:(lia) A1) as (o3 & l3 & e3 & Run3 & M3 & D3).
 do 3 eexists. exists (w+gr). split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run3)|]. split;[exact M3|]. split;[lia|].
 intro T. unfold lin3xx7_law.lawRow. etransitivity;[exact (D1 _)|]. rewrite D3. reflexivity.
Qed.
Theorem up_wide : lin3xy4_gate.wideRow k j -> raisedOK k j -> UpLink FE (rowsRuns [rowV k j true Carry]).
Proof.
 intros W Rs f mg lo hi Nf M1 L64 Lo Hi. pose proof (lin3xu0_row.row_wide k j K J) as Wd.
 assert (Cr:lin3xy6_rows.childRead k j (lin3e729_slots.slotRuns P (lin3xu0_walk.bareSlot k j)) FE).
 { intros mg1 R0 _. exists 1. split;[lia|]. intros y s Y Lim H. exact (lin3ya4_wide0.slot_wide k j K J W mg1 R0 y s Y ltac:(lia) H). }
 destruct (up_law _ _ (proj1 W) Cr Rs f mg lo hi Nf M1 L64 Lo Hi) as (mg' & B & L). exists mg'. split;[exact B|]. intros q s Q H. destruct (L q s Q H) as (o & l & e & q1 & R1 & A1 & W1 & D1).
 exists o,l,e,q1. split;[exact R1|]. split;[exact A1|]. split;[exact W1|]. intro T. rewrite (lin3ya4_wide0.law_carry k j W true). exact (D1 T).
Qed.
(* a paid row: lin3ya4_car1.raised_link from any front but FV *)
Theorem up_paid : Good k j -> kindOf k j=Paid -> raisedOK k j -> UpLink (kidF k j FE) (rowsRuns [rowV k j true Paid]).
Proof.
 intros G Pd Rs f mg lo hi Nf M1 L64 Lo Hi. pose proof G as (U13 & F & Z0). rewrite Pd in F. destruct F as (Lt & Tl). set (v:=lin3e729_caller.returnFields d r x).
 pose proof (lin3xu0_row.row_basic k j K J) as B. pose proof (lin3xu0_level.raise_grow d r x m ltac:(lia)) as Gr. unfold room,lin3xy6_rows.room,lin3xu0_level.cost in *.
 assert (R0:rOK mg) by (unfold lin3xs6_z_f10_guard.rOK;lia). assert (R2:rOK (mg+2)) by (unfold lin3xs6_z_f10_guard.rOK;lia).
 assert (Fr:kidF k j FE=botFront FE v).
 { unfold lin3xw1_row.kidF. rewrite Pd. unfold lin3v23_rowt.rowFront4,lin3f27_link.midFront. replace (m-x) with (S (m-x-1)) by lia. fold v. destruct v as [[[a1 a2] [a3|]] [a4|]];reflexivity. }
 rewrite Fr. exists (mg+botMg v)%Z. split;[pose proof (lin3f27_fold.botMg_bound v);lia|]. change (rowsRuns [rowV k j true Paid]) with (rowRuns d r x (S m) v). intros q s Q H.
 destruct (Z_le_gt_dec (valueAt d r m 0) (lin3e9_unit.AP P)) as [Sv|Gn].
 - assert (B':lin3f59_rows.basicRow (d,r,x,S m,v)) by exact (conj eq_refl (proj2 B)).
   pose proof (lin3ya8_z_xt0_krow.tall_link4_lean k (S j) mg d r x (S m) f lo hi K ltac:(lia) B' (lin3xu0_row.row_lam k j K J) (lin3xu0_row.row_size k j K J) (lin3xu0_row.row_rapid k j K J)
    (lin3xu0_row.row_marked k j K J Lt) ltac:(lia) (lin3ya2_lean.row_lean k j x K J ltac:(lia) (le_n _)) ltac:(lia) Tl ltac:(replace (S m-1) with m by lia;exact Sv) R0 R2 L64 ltac:(lia) ltac:(lia)) as (_ & L1).
   assert (F1':lin3v23_rowt.rowFront4 d r x (S m) (lin3e729_caller.returnFields d r x) f=botFront FE v).
   { unfold lin3v23_rowt.rowFront4,lin3f27_link.midFront. replace (S m-x) with (S (m-x)) by lia. fold v. destruct v as [[[a1 a2] [a3|]] [a4|]];reflexivity. }
   rewrite F1' in L1. cbn [lin3f27_fold.rowsMg length lin3f27_fold.liftP lin3f27_fold.rowsGrow lin3f27_fold.rowsRuns] in L1. fold v in L1.
   destruct (L1 q s Q H) as (o & l & e & q1 & R1 & A1 & W1 & D1). exists o,l,e,q1. split;[exact R1|]. split;[exact A1|]. split;[lia|exact D1].
 - destruct (front_rowAt _ _ _ _ _ Nf H) as (fb & _ & Hb).
   destruct (lin3ya4_car1.gone_read k j K J G Pd Rs mg fb lo hi q s Gn R0 R2 L64 ltac:(lia) ltac:(lia) Q Hb) as (o & l & e & q' & Run & Mg & W & D). fold v in Mg,D.
   exists o,l,e,q'. split;[exact Run|]. split;[exact Mg|]. split;[lia|exact D].
Qed.
Theorem up_tied : 2<=j -> x=m -> 13<=x -> (tollL P<=rowPrice d r x)%Z -> raisedOK k j -> UpLink (kidF k j FE) (rowsRuns [rowV k j true Tie]).
Proof.
 intros J2 Te U13 Tl Rs f mg lo hi Nf M1 L64 Lo Hi. assert (R0:rOK mg) by (unfold lin3xs6_z_f10_guard.rOK;lia). assert (R2:rOK (mg+2)) by (unfold lin3xs6_z_f10_guard.rOK;lia).
 pose proof (lin3xu0_row.row_basic k j K J) as B. pose proof (lin3xu0_row.row_wide k j K J) as Wd. pose proof (lin3xu0_row.row_plain k j K J) as Pl.
 assert (Tm:(tollL P<=rowPrice d r m)%Z) by (rewrite <-Te;exact Tl).
 destruct (lin3xz2_row.tie_ready k j K J J2 Te Tm ltac:(lia)) as (V & Li & Rp & Du & Lu & Mk).
 destruct (lin3ya2_lean.row_lean k j x K J ltac:(lia) (le_n _)) as (Cl & HA & HB & HC).
 pose proof (lin3xt0_kvis.slot_basic d r x m B ltac:(lia)) as Sl. set (v:=lin3e729_caller.returnFields d r x) in *.
 assert (Fr:kidF k j FE=botFront FE v).
 { unfold lin3xw1_row.kidF. rewrite (proj2 (lin3xv6_cover.tie_kind k j) Te). unfold lin3v23_rowt.rowFront4,lin3f27_link.midFront. replace (m-x) with 0 by lia. fold v.
   assert (A:forall c,lin3f27_link.afterGaps FE c=FE) by (intros [|c];reflexivity). rewrite A. destruct v as [[[a1 a2] [a3|]] [a4|]];reflexivity. }
 rewrite Fr. pose proof (lin3xu0_level.raise_grow d r x m ltac:(lia)) as Gr. unfold room,lin3xy6_rows.room,lin3xu0_level.cost in *.
 exists (mg+botMg v)%Z. split;[pose proof (lin3f27_fold.botMg_bound v);lia|]. change (rowsRuns [rowV k j true Tie]) with (rowRuns d r x (S m) v).
 destruct Rs as [Sv|Sp].
 - assert (B':lin3f59_rows.basicRow (d,r,x,S m,v)) by exact (conj eq_refl (proj2 B)).
   pose proof (lin3ya8_z_xt0_krow.tall_link4_lean k (S j) mg d r x (S m) f lo hi K ltac:(lia) B' (lin3xu0_row.row_lam k j K J) (lin3xu0_row.row_size k j K J) Rp Mk ltac:(lia) (conj Cl (conj HA (conj HB HC))) ltac:(lia) Tl ltac:(replace (S m-1) with m by lia;exact Sv) R0 R2 L64 ltac:(lia) ltac:(lia)) as (_ & L1).
   assert (F1':lin3v23_rowt.rowFront4 d r x (S m) (lin3e729_caller.returnFields d r x) f=botFront FE v).
   { unfold lin3v23_rowt.rowFront4,lin3f27_link.midFront. replace (S m-x) with 1 by lia. fold v. destruct v as [[[a1 a2] [a3|]] [a4|]];reflexivity. }
   rewrite F1' in L1. cbn [lin3f27_fold.rowsMg length lin3f27_fold.liftP lin3f27_fold.rowsGrow lin3f27_fold.rowsRuns] in L1. fold v in L1.
   intros q s Q H. destruct (L1 q s Q H) as (o & l & e & q1 & R1 & A1 & W1 & D1). exists o,l,e,q1. split;[exact R1|]. split;[exact A1|]. split;[lia|exact D1].
 - pose proof (lin3xy0_row.toll_ap k j K J) as Ta. pose proof Sp as (Ov & C64 & _).
   assert (Pf:lin3e725_tag.pricesFit d r x (x/2)) by exact (lin3i17_zone.cut_gaps d r x _ _ B ltac:(lia)).
   destruct (lin3e663_drift.reached_bar d r x (x/2) (le_n _) (Z.lt_le_trans _ _ _ Ta Tl)) as (Fo & _).
   pose proof (lin3e716_turn.digits_from d r (S j) x V Li Mk Fo x (le_n _)) as Dg.
   assert (H2:1<x/2) by (apply (Nat.div_le_lower_bound x 2 2);lia).
   assert (W0:wideMarker d r m=0) by exact (lin3x92_cap.marker_gone d r m Ov).
   intros q s Q H0. destruct (front_rowAt _ _ _ _ _ Nf H0) as (fb & _ & H). pose proof (Nat.Div0.mul_div_le x 2) as X2. unfold lin3f27_link.rowGrow in *. rewrite <-Te in Ov,C64,W0,Hi,Gr|-*. replace (x-x) with 0 in * by lia. cbn [lin3e716_iter.savedCount Nat.mul] in *.
   destruct (lin3xs6_z_xf5_read.gone_zeroL d r x mg fb x (x/2) q 3 s M1 ltac:(lia) Lu HB HC (le_n _) W0 H2 Pf Dg ltac:(lia) ltac:(lia) Ov
     (fun T0=>lin3x92_scan.zero_fee d r x x (q+P+1) Pl Cl ltac:(lia) ltac:(lia) ltac:(lia) W0 T0 ltac:(rewrite lin3e93_sweep.p4_eq;pose proof (lin3xy0_row.toll_pos k j K J);assert (0<4^Z.of_nat P)%Z by (apply Z.pow_pos_nonneg;lia);lia)) H) as (o1 & l1 & e1 & Run1 & A1 & D1).
   cbn iota in A1.
   destruct (slot_reads mg v (q+P+3+x/2+(if fb then 1 else 0)) e1 R0 R2 Sl ltac:(destruct fb;lia) ltac:(destruct fb;lia) A1) as (o2 & l2 & e2 & y & Run2 & A2 & W3 & D2).
   do 3 eexists. exists y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact A2|]. split;[destruct fb;lia|].
   intro T. unfold lin3f27_link.rowRuns,lin3e766_roll.afterPasses. replace (S x-x) with 1 by lia. cbn [lin3e716_iter.savedCount lin3e716_iter.rearAfter]. rewrite !Nat.add_0_r,W0. change (lin3e594_prefix.passGaps d r (S x) 0) with (@nil N). cbn [lin3e20_zone.trailRuns]. rewrite D1,D2. reflexivity.
Qed.
End Row.

(* lin3ya4_wide0, by hand (stage lin3ya4): A ROW UNPAID AT A DATE 0 mod 4 FOR EVERY PRICE WITH 15 A <= 352 TOPS (lin3xy4_gate.wideRow; lin3xu0_state.Fact Carry stops at 5.5 tops), FOR THE CHILD.
   slot_wide   : its slot, one gap, is read by the child's register (lin3xy6_law.slot0), any row: lin3xv7_slot.edge_token in place of lin3xu0_walk.bare_slot.
   read_wide   : lin3ya4_car1.carry_read for it;   read_raised : lin3ya4_again0.carry_raised for it.
   cross_wide  : row two of this kind, row three in ANY state of lin3xx7_state (not only paid): the arrival leaves row three with its deadline one later, and the machine is at the root.
   No level cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e716_fields lin3xy4_gate lin3xy4_raise lin3xy6_law lin3xy6_walk lin3xy6_raise lin3xv7_slot lin3xx7_law lin3xx7_state lin3xd7_spent lin3i12_fee lin3e725_tag lin3e768_pass lin3e565_seed lin3e565_tail lin3xi2_spent lin3xi2_seed lin3xs6_z_f23_read lin3xs6_z_e714_step lin3xs6_z_f10_guard lin3xs6_z_f27_link lin3xu3_core lin3e136_foldv lin3e131_foldw lin3e123_tg lin3e93_sweep lin3e105_skel lin3e707_cost lin3x11_debris lin3e714_train lin3f79_base lin3e729_slots lin3e729_inner lin3f27_fold lin3e786_clock lin3e786_rear lin3e668_law lin3e671_law lin3e653_start lin3e554_source lin3e437_six lin3xu0_walk lin3e669_align.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3e573_order lin3xu0_state lin3xv6_kind lin3xv6_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Local Opaque lin3e93_sweep.p4 lin3e570_row.rowPrice lin3e729_caller.returnFields valueAt tollL lin3e659_bound.wideMarker lin3e671_law.rootDate.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FE := lin3f27_link.FE.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation frontAt := lin3xs6_z_f27_link.frontAt.
Local Notation limit := lin3e714_train.limit.
Local Notation wideRow := lin3xy4_gate.wideRow.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation slotB k j := (lin3e729_slots.slotRuns (dP (rD k j)) (lin3xu0_walk.bareSlot k j)).
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Hypothesis W : wideRow k j.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Lemma gap_wide : exists h G,lin3xu0_walk.bareSlot k j=(h,G,None,None) /\ lin3e105_skel.rN G=3 /\ (lin3e93_sweep.p4 P<=Z.of_N G<=64*lin3e93_sweep.p4 (Pnx P))%Z.
Proof.
 destruct W as (Er & M4 & Ch). destruct Er as (Ev & Jm & X12 & Cap & Tl & Toll & H0 & Last).
 pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_reg k j K J) as R. pose proof (proj1 (proj2 Pl)) as D4.
 pose proof (lin3xi2_spent.date40 x M4 ltac:(lia)) as Y. set (t:=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)) in *.
 assert (Ym:(rowPrice d r x mod 4=3)%Z) by exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)).
 assert (Y0:(0<=rowPrice d r x)%Z).
 { pose proof (proj1 Pl) as V'. pose proof (Nat.Div0.mul_div_le x 2).
   exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V'))))) (lin3e669_align.floor_value d r x (x/2) V' ltac:(lia))). }
 pose proof (fun a A=>lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A) as Early.
 destruct (lin3xv7_slot.edge_token P _ _ (rowPrice d r x) R D4 (Early (S t) ltac:(unfold t,lin3e565_seed.thirdDate in *;lia)) (Early (S (S t)) ltac:(unfold t,lin3e565_seed.thirdDate in *;lia)) Y0 Ym Ch) as (Gb & G3).
 pose proof (lin3f27_link.p4_nonneg P) as N0.
 do 2 eexists. split;[reflexivity|]. unfold lin3e768_pass.backGap. fold t. change 2%N with (Z.to_N 2). rewrite <-Z2N.inj_sub by lia.
 split;[|rewrite Z2N.id;[exact Gb|exact (Z.le_trans _ _ _ N0 (proj1 Gb))]].
 apply (lin3xu3_num.rN_of _ 3 ltac:(lia)). rewrite Z2N.id by exact (Z.le_trans _ _ _ N0 (proj1 Gb)). exact G3.
Qed.
Theorem slot_wide mg : rOK mg -> lin3xy6_law.slot0 1 1 P mg FE (slotB k j).
Proof.
 intros R0 y s Y Lim H. destruct gap_wide as (h0 & G & Sl & G3 & Gb). pose proof (lin3xu0_row.row_wide k j K J) as Big. set (Q:=Pnx P) in *.
 pose proof (lin3e707_cost.small_cost P y ltac:(lia) ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(lin3e93_sweep.p4 P<=lin3e93_sweep.p4 Q)%Z) by (apply lin3x11_debris.p4_mono;unfold Q,Pnx;lia). pose proof (lin3e714_train.big_price P ltac:(lia)) as X1.
 pose proof (lin3xs6_z_f23_read.lift_any mg (lin3e93_sweep.p4 P) Q lin3e93_sweep.KE 0 y 3 s R0 (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
 assert (M0:(0<=mg)%Z) by (unfold lin3xs6_z_f10_guard.rOK in R0;lia).
 destruct (lin3xs6_z_e714_step.bank_marker (mg+1) (lin3e93_sweep.p4 Q) lin3e93_sweep.KE 0 y 3 s G ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold Q,Pnx in Y;lia) ltac:(discriminate) H1 ltac:(cbn [lin3e123_tg.mkGc];lia) ltac:(lia)) as (a & E & V).
 rewrite G3 in V. do 2 eexists. exists a. split;[exact (lin3xu3_core.itemX 0 s (lin3e136_foldv.VW (lin3e131_foldw.WM G)) a E)|]. split.
 - unfold lin3xs6_z_f27_link.frontAt. cbn [lin3f27_link.fK lin3f27_link.fH]. replace (y+1) with (S y) by lia. exact V.
 - intro R. rewrite Sl. reflexivity.
Qed.
Lemma half_wide : S x/2=x/2.
Proof. destruct W as ((Ev & _) & _). exact (lin3xd7_spent.half_evenS x Ev). Qed.
Lemma law_carry b T : rowsRuns [rowV k j b Carry] T=lin3xx7_law.lawRow k j (lim k j b) (slotB k j) T.
Proof. unfold lin3xx7_law.lawRow,rowV. cbv zeta. cbn [lin3f27_fold.rowsRuns]. unfold lin3f27_link.rowRuns. rewrite half_wide. reflexivity. Qed.
Theorem read_wide mg fr y s : rOK mg -> 64<=y -> Z.to_nat (mg-536870912)+(Pnx P+37)<=y+(m-S x)*(P+3) -> y+(m-S x)*(P+3)+2*m+6<=limit P -> frontAt mg P fr y s ->
 exists obj len e y',lin3f79_base.StepOKL s obj len e /\ frontAt (mg+1) (Pnx P) FE y' e /\ y<=y'<=y+(m-S x)*(P+3)+x/2+2 /\
  forall T,den (rowsRuns [rowV k j false Carry] T) 0inf=obj (den T 0inf).
Proof.
 intros R0 Y64 Lo Hi H. pose proof (proj1 W) as Ev. assert (Jm:S x<m) by exact (proj1 (proj2 Ev)). pose proof (Nat.Div0.div_le_upper_bound x 2 x ltac:(lia)) as X2.
 destruct (lin3xy6_walk.even_walk k j K J Ev (slotB k j) FE 1 1 mg fr y y (slot_wide mg R0) R0 Y64 Lo ltac:(lia) y s (conj (le_n _) (le_n _)) H) as (o & l & e & y' & Run & M & B & D).
 exists o,l,e,y'. split;[exact Run|]. split;[exact M|]. split;[lia|]. intro T. rewrite law_carry. exact (D T).
Qed.
Theorem read_raised mg q s : raisedOK k j -> rOK mg -> rOK (mg+1) -> 64<=q -> Z.to_nat (mg-536870912)+(Pnx P+37)<=q+(m-x)*(P+3) -> q+(m-x)*(P+3)+2*m+4*P+13<=limit P -> frontAt mg P FE q s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) FE y e /\ q+(m-x)*(P+3)<=y+1 /\ y<=q+(m-x)*(P+3)+x/2+1 /\
  forall T,den (rowsRuns [rowV k j true Carry] T) 0inf=o (den T 0inf).
Proof.
 intros Rs R0 R1 Q Lo Hi H.
 destruct (lin3xy6_raise.even_raised k j K J mg q s (slotB k j) FE 1 1 (proj1 W) ltac:(lia) ltac:(lia) (slot_wide mg R0) Rs R0 R1 Q Lo Hi H) as (o & l & e & y & Run & M & B1 & B2 & D).
 exists o,l,e,y. split;[exact Run|]. split;[exact M|]. split;[exact B1|]. split;[exact B2|]. intro T. rewrite law_carry. exact (D T).
Qed.
End Row.
(* the arrival: row three in any state *)
Theorem cross_wide n0 st A c : let n:=S n0 in let k:=level n in 7<=k -> wideRow k 0 -> lin3xx7_state.xFact k 1 st -> rU k 1<rM k 1 -> lin3e729_inner.beforeTwo n (lin3xx7_state.xrowB k 1 false st A) c ->
 exists dst,c -[tm]->+ dst /\ lin3xi2_seed.atRootB n (rowsRuns [rowV k 0 false Carry] (lin3xx7_state.xrowB k 1 true st A)) dst.
Proof.
 intros n k K Wd F3 Lt3 (z0 & Start & Row). set (C:=lin3e671_law.rootDate k). pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 pose proof (proj1 (lin3e668_law.final_bounds k C K F)) as Jj. pose proof (lin3e653_start.computed_second k K) as X.
 pose proof (lin3xy4_gate.visit_wide n 0 K ltac:(lia) Wd (lin3e786_clock.endClock n C c) (lin3xx7_state.xrowB k 1 false st A) (lin3xx7_state.xrowB k 1 true st A) z0 c) as Vis.
 pose proof (proj1 Wd) as (_ & _ & _ & _ & Tl & _). pose proof (lin3xy4_raise.raise_state k 1 K ltac:(lia) Lt3 st A F3) as Up. fold k in Vis.
 set (m:=lin3e668_law.finalCall C) in *. set (x:=lin3e653_start.horizonX k) in *.
 change (rU k 0) with x in Vis,Tl. change (rM k 0) with (S m) in Vis. change (rD k 0) with (lin3e437_six.secondD k) in Vis,Tl. change (rR k 0) with (lin3e554_source.initialUpper k) in Vis,Tl.
 assert (Begin:lin3e786_clock.endClock n C c (lin3xx7_state.xrowB k 1 false st A) x z0 c).
 { unfold lin3e786_clock.endClock. cbv zeta. fold m. rewrite (proj2 (Nat.leb_le _ _) Jj). split;[apply evstep_refl|exact Start]. }
 destruct (Vis (lin3e786_clock.end_flexible _ _ _) (lin3e786_clock.end_walking n C c K F) Up Begin Row) as (dst & _ & Out).
 unfold lin3e786_clock.endClock in Out. cbv zeta in Out. fold m in Out. rewrite (proj2 (Nat.leb_gt (S m) m) ltac:(lia)) in Out. destruct Out as (Run & At).
 exists dst. split;[exact Run|]. split;[exact At|]. split;[|exact Logic.I].
 exact (eq_ind_r (fun T=>lin3e716_fields.secondRear k C T) (lin3e786_rear.low_rear k C _ K F Tl) (law_carry k 0 Wd false _)).
Qed.

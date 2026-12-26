(* lin3yb7_w_yb1_kind9 (stage lin3yb1), header by work/lin3yb1/gen_kind9.py, text by hand: THE ROW LAWS THAT EXIST, IN THE FORM OF lin3yb7_w_yb1_kindA.rowLaw.
   rowGap9 k m i = rowRest (missed, no leaning law) or row_edge or row_high2 or row_mid2 or carry_top / _mid / _tied: lin3yb7_w_yb1_ckind6.rowGapC with row_miss cut down to lin3yb7_w_xy2_kind.rowRest.
   goneAt : a missed row on an even low date whose marker 0 is spent at the deadline (lin3yb7_w_xy2_kind.twoGone is the case i = 0).
   law9   : a row off rowGap9 has a law; visited once more too, off goneAt.   carry9 : what a carrying row off the gaps owes.
   rows_off9, bumped_off9 -> lin3xy2_step.rowsGivenM.   No level by itself, no step bound. *)
From L3 Require lin3yb7_w_yb1_one lin3yb1_kind2 lin3yb1_crows lin3yb1_carry lin3yb7_w_yb1_bare lin3xt3_lcut lin3xt3_lrows lin3xt3_lorbit lin3exv_edge lin3xs6_z_xk4_kind lin3e786_good lin3e774_third lin3h32_line lin3h36_four lin3h30_ladder.

From L3 Require lin3yb1_kind lin3yb1_four lin3yb1_again lin3yb1_rows2 lin3yb1_own lin3yb1_root.
From L3 Require lin3e227_relay lin3e27_geo lin3e38_lvl lin3e40_w4 lin3e227_upper lin3e9_unit lin3e318_three lin3e39_inst lin3e41_fin lin3e41_tow lin3e565_seed lin3e565_tail lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e774_land lin3e774_residue lin3e774_third lin3e786_good lin3e772_index lin3ex6_open lin3ex6u_c_i40_toll lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h17_e546_gate lin3h22_values lin3h32_rows lin3h36_four lin3h68_price lin3i27_grow lin3i31_tower lin3i37_inst lin3i37_row lin3i38_kept lin3i43_cut lin3i43_rows lin3w11_mass lin3w11_rows lin3x12_guard lin3x12_line lin3x17_row lin3x20_guard lin3xg2_orbit lin3xg2_row lin3xg2_rows lin3xk4_rows lin3xs6_z_xk4_kind lin3xs6_z_xg2_kind lin3xs6_z_f10_guard lin3xt3_lcut lin3xt3_lorbit lin3xt3_lrows lin3ya8_z_xt0_lkind lin3ya8_z_xt0_line lin3ya8_z_xt3_lfree lin3ya3_rows lin3xg2_free lin3xv6_kind lin3e304_many lin3e555_order lin3ya7_rest lin3e257_budget lin3h36_four
  lin3yb1_date lin3yb1_rect lin3yb1_zero lin3yb1_paid.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap.
Import ListNotations.
Unset Nia Cache.
Unset Lia Cache.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
From L3 Require lin3yb7_w_xy1_ckind lin3xy2_low.
From L3 Require lin3xw4_row lin3xw4b_row lin3xv9_deep lin3xu2_core lin3yb7_w_xy2_win lin3yb7_w_xy2_lean lin3xu0_row lin3xg2_orbit lin3e437_six.
From L3 Require Import lin3b2_rle lin3xy2_tape lin3yb7_w_xy2_rows lin3xy2_step.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation threshold := lin3e304_many.threshold.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lG := lin3yb1_date.lG.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation sl := lin3yb1_date.sl.

Local Notation rowGap := lin3yb1_kind.rowGap.

Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation linkC := lin3yb1_crows.linkC.
Local Notation keepRow := lin3yb1_again.keepRow.
Local Notation rowEnd := lin3ya3_rows.rowEnd.
Local Notation carryEnd := lin3yb1_carry.carryEnd.
Local Notation bareOf := lin3yb1_carry.bareOf.
Local Notation dueOf := lin3xt3_lcut.dueOf.
Local Notation FE := lin3f27_link.FE.
Local Notation lX := lin3yb1_date.lX.
Local Notation row_carry := lin3yb1_kind.row_carry.
From L3 Require lin3yb7_w_yb1_ckind lin3yb7_w_xy1_kind lin3yb7_w_xy1_kind2 lin3yb7_w_xy1_orbit lin3yb7_w_xy1_cone lin3yb7_w_xy1_crows.
Local Notation tallAt := lin3yb7_w_yb1_ckind.tallAt.
Local Notation carry_top := lin3yb7_w_yb1_ckind.carry_top.
Local Notation carry_mid := lin3yb7_w_yb1_ckind.carry_mid.
Local Notation carry_tied := lin3yb7_w_yb1_ckind.carry_tied.
Local Notation carry_tall := lin3yb7_w_yb1_ckind.carry_tall.
Local Notation carryGap := lin3yb7_w_yb1_ckind.carryGap.
Local Notation rowGapC := lin3yb7_w_yb1_ckind.rowGapC.
Local Notation next_mark := lin3yb7_w_yb1_ckind.next_mark.
Local Notation paidN := lin3yb7_w_yb1_ckind.paidN.
Local Notation tieN := lin3yb7_w_yb1_ckind.tieN.
Local Notation carryN := lin3yb7_w_yb1_ckind.carryN.
Local Notation dateN := lin3yb7_w_yb1_ckind.dateN.
Local Notation wordN := lin3yb7_w_yb1_ckind.wordN.
Local Notation frontN := lin3yb7_w_yb1_ckind.frontN.
Local Notation two_names := lin3yb7_w_yb1_ckind.two_names.
Local Notation last_split := lin3yb7_w_yb1_ckind.last_split.
Local Open Scope nat_scope.
Local Notation rowGrow := lin3f27_link.rowGrow.
From L3 Require lin3yb7_w_xy2_kind.
Local Notation FV := lin3f27_link.FV.
Local Notation front := lin3f27_link.front.
Local Notation rear := (option (list run->list run)).
From L3 Require lin3yb7_w_yb1_ckind6 lin3yb7_w_yb1_kindA.
From L3 Require Import lin3yb7_w_yb1_kindA.
Local Notation rowRest := lin3yb7_w_xy2_kind.rowRest.
Local Notation missN := lin3yb7_w_xy2_kind.missN.
Local Notation carryL := lin3yb7_w_xy2_kind.carryL.
Local Notation carryG6 := lin3yb7_w_yb1_ckind6.carryGap.
Definition rowGap9 (k m i:nat) : Prop := rowRest k m i \/ lin3yb1_kind.row_edge k m i \/ lin3yb1_kind.row_high2 k m i \/ lin3yb1_kind.row_mid2 k m i \/ carryG6 k m i.
Definition goneAt (k m i:nat) : Prop := lin3yb1_kind.row_miss k m i /\ lU k m i mod 2=0 /\ (100*lP k i (lU k m i)<867*4^Z.of_nat (lSz k i))%Z /\ (AP (lSz k i)<lX k i (lM k m i) 0)%Z.
Theorem gap9_in k m i : rowGap9 k m i -> lin3yb7_w_yb1_ckind6.rowGapC k m i.
Proof. unfold rowGap9,lin3yb7_w_yb1_ckind6.rowGapC,lin3yb7_w_xy2_kind.rowRest. tauto. Qed.
Theorem gap9_old k m i : rowGap9 k m i -> lin3yb7_w_xy2_kind.rowGapL k m i.
Proof. unfold rowGap9,lin3yb7_w_xy2_kind.rowGapL,lin3yb7_w_yb1_ckind6.carryGap,lin3yb7_w_yb1_ckind.carryGap. tauto. Qed.
(* the row above a carrying row is not spent, off the gaps *)
Lemma gone_off k m j : carryL k m j=true -> ~rowGap9 k m (S j) -> ~goneAt k m (S j).
Proof.
 intros C NG (Ms & Ev & Lo & Sp). apply NG. left. split;[exact Ms|]. do 2 right. split;[exact Ev|]. split;[exact Lo|right]. split;[|exact Sp].
 exists j. split;[reflexivity|]. unfold lin3yb7_w_xy2_kind.carryL in C. apply andb_prop in C as [C _]. exact C.
Qed.
(* THE LAW OF A ROW OFF THE GAPS *)
Theorem law9 n m b i : ~rowGap9 (level n) m i -> (b=true -> ~goneAt (level n) m i) -> lU (level n) m i<lM (level n) m i -> rowLaw n m b (carryL (level n) m i) i.
Proof.
 intros NG Gn Lt d W xs pm F. set (ka:=level n) in *. unfold rowFacts in F. cbv zeta in F. fold ka in F.
 destruct F as ((K & I) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & Big) & Ze & (Up & Pm) & Gd & Rd & (Fh & Fc) & _).
 assert (Tb:tieN ka m i=false) by (unfold lin3yb7_w_yb1_ckind.tieN;apply Nat.eqb_neq;lia). unfold rowGives.
 destruct (missN ka m i) eqn:Ms.
 - assert (Cs:carryL ka m i=false) by (unfold lin3yb7_w_xy2_kind.carryL;rewrite Ms;apply andb_false_r). rewrite Cs.
   assert (NL:~lin3yb7_w_xy2_kind.rowGapL ka m i).
   { pose proof (lin3yb7_w_xy2_kind.miss_true _ _ _ Ms) as (_ & Ab & _). intros [G|[G|[G|[G|G]]]].
     - apply NG;left;exact G.
     - destruct G as (_ & Cap & _). lia.
     - apply NG;do 2 right;left;exact G.
     - apply NG;do 3 right;left;exact G.
     - assert (Rc:row_carry ka m i) by (destruct G as [G|[G|[G|G]]];exact (proj1 G)). destruct Rc as (_ & Cap & _). lia. }
   destruct (lin3yb7_w_xy2_kind.lean_any n m i d W xs pm K I El Ek Ep R Ra Li Co Dh Mny Bw Ma U9 Big Ze Up Pm Fh Fc Ms NL) as (o & fo & Any).
   destruct (Any (wordN ka m i d (xs 0))) as (A & B & C & E). exists (lU ka m i),(wordN ka m i d (xs 0)),(Some o),(fun _:front=>fo).
   split;[exact A|]. split;[exact B|]. split;[intros _;exact C|]. split;[|split;[lia|discriminate]].
   intros Eb Mk _. apply (E Mk). intros Ev Lo. destruct (Z_lt_ge_dec (AP (lSz ka i)) (lX ka i (lM ka m i) 0)) as [H|H];[exfalso|exact (Z.ge_le _ _ H)].
   exact (Gn Eb (conj (lin3yb7_w_xy2_kind.miss_true _ _ _ Ms) (conj Ev (conj Lo H)))).
 - assert (Cq:carryL ka m i=carryN ka m i) by (unfold lin3yb7_w_xy2_kind.carryL;rewrite Ms;apply andb_true_r). rewrite Cq.
   assert (N6:~lin3yb7_w_yb1_ckind6.rowGapC ka m i).
   { intros [G|G];[exact (lin3yb7_w_xy2_kind.miss_false _ _ _ Ms G)|apply NG;right;exact G]. }
   destruct (lin3yb7_w_yb1_ckind6.any_kind n m i d W xs pm K ltac:(fold ka;lia) El Ek Ep R Ra Li Co Dh Mny Bw Ma U9 Big Ze Up Pm N6 Gd Rd Tb) as (A & B & C & E & T & F). fold ka in A,B,C,E,T,F.
   exists (dateN ka m i),(wordN ka m i d (xs 0)),(@None (list run->list run)),(frontN ka m i).
   split;[unfold endBM;destruct (carryN ka m i);[exact (conj A eq_refl)|exact (end_plain _ _ _ _ _ _ A)]|]. split;[exact B|].
   split;[intro Rm;exact (link_plain _ _ _ _ _ _ _ _ C Rm)|]. split;[intros _ Mk Rm;exact (link_plain _ _ _ _ _ _ _ _ (E Mk) Rm)|]. exact (conj T F).
Qed.
Section Kind.
Variables (n m c:nat).
Local Notation ka := (level n).
Local Notation M := (level n-6).
Local Notation U := (lU (level n) m).
Local Notation D := (lM (level n) m).
Local Notation h2x := (lin3yb1_date.h2 (level n) m).
Local Notation q2 := (lin3yb1_date.s2 (level n) m).
Local Notation Hf := (lin3yb1_date.hf (level n) m).
Local Notation qf := (lin3yb1_date.sf (level n) m).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)).
Local Notation Mj := (Mf h2x Hf).
Hypothesis K : 9<=ka<=ka.
Hypothesis Lf : lin3ex6_open.openReady ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Tp : lin3yb1_date.topDatesL ka m.
Hypothesis NT : U 0<m.
Hypothesis CM : c<M.
Hypothesis Ti : rowTies M c Hf qf.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let Two := lin3yb7_w_xy1_kind.Two n m c K Lim Tp NT CM.
Let Rect := lin3yb7_w_xy1_kind.Rect n m c K Lf Lim Tp NT CM.
Let low := lin3yb1_kind.low n m K Tp.
Let base2 := lin3yb1_kind.base2 n m K Lim.
Lemma carry_facts i : carryL ka m i=true -> row_carry ka m i.
Proof.
 intros C. unfold lin3yb7_w_xy2_kind.carryL in C. apply andb_prop in C as [C Nm]. apply negb_true_iff in Nm. unfold lin3yb7_w_yb1_ckind.carryN,lin3yb7_w_yb1_ckind.tieN,lin3yb7_w_yb1_ckind.paidN in C. apply andb_prop in C as [C Q3]. apply andb_prop in C as [T Pb]. apply Nat.eqb_eq in Q3. apply negb_true_iff in T,Pb. apply Nat.eqb_neq in T. apply Z.leb_gt in Pb.
 assert (Ltd:U i<D i) by (pose proof (lin3yb1_date.date_dead ka m i);lia). split;[exact Ltd|]. split;[|exact Q3].
 destruct (Z_lt_ge_dec (AP (lSz ka i)) (lP ka i (U i))) as [A|A];[exfalso;apply (lin3yb7_w_xy2_kind.miss_false _ _ _ Nm);split;[exact Ltd|lia]|lia].
Qed.
(* marker 0 of row j+3 at its deadline when row j+2 has slot 3 and a price up to 5.5 X *)
Lemma mark_gen j d r W : j<=M -> sl (U j)=3 -> (2*lP ka j (U j)<=11*4^Z.of_nat (lSz ka j))%Z -> LvD d -> dlam d=lamT (S j) -> dkap d=kapT ka (S j) -> dP d=PL ka (S (S j)) -> lin3e27_geo.vL (lamT (S j)) (kapT ka (S j)) r=W -> (16336*W=lin3w11_mass.massR ka j)%Z ->
 markR (ds j) (bT j) (D (S j)).
Proof.
 intros J Q3 C11 Dv El Ek Ep B Ma. pose proof (low j ltac:(lia)) as L49.
 destruct (lin3yb1_date.split_date (U j) ltac:(lia)) as (Eu & _). rewrite Q3 in Eu.
 destruct (lin3xg2_rows.coords n j) as (El' & Ek' & Ep'). change (D (S j)) with (thirdLength (U j)). rewrite (lin3i27_grow.baseT_low n d2 ds j).
 assert (E4:U j=4*(thirdLength (U j)+3)) by (unfold thirdDate in Eu;lia). set (t:=thirdLength (U j)+3) in *. replace (thirdLength (U j)) with (t-3) by (unfold t;lia).
 refine (next_mark ka j d r W (ds j) (xs j 0) _ t K7 Dv El Ek Ep B Ma (proj1 (Rect j J)) El' Ek' Ep' (lin3yb7_w_xy1_kind.base_row n m c K Lf Lim Tp NT CM j J) (lin3xg2_rows.row_mass n K j) ltac:(lia) _).
 rewrite (lin3yb1_rect.value_is ka j d r (4*t) (2*t) W Dv El Ek B Ma ltac:(lia)),Ep. unfold lin3yb1_date.lP in C11. rewrite E4 in C11. replace (4*t/2) with (2*t) in C11 by (apply (Nat.div_unique (4*t) 2 (2*t) 0);lia).
 change (PL ka (S (S j))) with (lSz ka j). pose proof (Z.pow_nonneg 4 (Z.of_nat (lSz ka j)) ltac:(lia)). lia.
Qed.
Lemma mark_row j : j<=M -> sl (U j)=3 -> (2*lP ka j (U j)<=11*4^Z.of_nat (lSz ka j))%Z -> markR (ds j) (bT j) (D (S j)).
Proof.
 intros J Q3 C11. destruct j as [|i].
 - destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). exact (mark_gen 0 d2 amK _ J Q3 C11 (proj1 Two) El Ek Ep base2 (lin3x12_line.line_two ka K7)).
 - destruct (lin3xg2_rows.coords n i) as (El & Ek & Ep).
   exact (mark_gen (S i) (ds i) (xs i 0) _ J Q3 C11 (proj1 (Rect i ltac:(lia))) El Ek Ep (lin3yb7_w_xy1_kind.base_row n m c K Lf Lim Tp NT CM i ltac:(lia)) (lin3xg2_rows.row_mass n K i)).
Qed.
(* what a carrying row below 5.5 X owes, unless the row above is tied *)
Theorem carry9 i : i+5<=ka -> ~carryG6 ka m i -> carryL ka m i=true -> carryOK n m i.
Proof.
 intros I Nc C. pose proof (carry_facts i C) as Rc.
 assert (H6:S i+5<=ka).
 { destruct (Nat.eq_dec i (ka-5)) as [E|N];[exfalso|lia]. pose proof Tp as Tp1. destruct Tp1 as (_ & _ & _ & _ & E5 & M5). destruct Rc as (L & _). rewrite E in L. lia. }
 assert (C11:(2*lP ka i (U i)<=11*4^Z.of_nat (lSz ka i))%Z).
 { destruct (Z_le_dec (2*lP ka i (U i)) (11*4^Z.of_nat (lSz ka i))) as [H|H];[exact H|exfalso;apply Nc;left;split;[exact Rc|left;exact (proj1 (Z.nle_gt _ _) H)]]. }
 unfold carryOK. cbv zeta. split;[exact H6|]. split;[exact (proj1 Rc)|]. split;[|exact (mark_row i ltac:(lia) (proj2 (proj2 Rc)) C11)].
 destruct (Nat.eq_dec (U (S i)) (D (S i))) as [E|E];[exfalso;apply Nc;do 2 right;exact (conj Rc E)|]. pose proof (lin3yb1_date.date_dead ka m (S i)). lia.
Qed.
Hypothesis NG : forall i,i+5<=ka -> ~rowGap9 ka m i.
Lemma laws9 i : i+5<=ka -> U i<D i -> rowLaw n m (belowA (carryL ka m) i) (carryL ka m i) i.
Proof.
 intros I Lt. apply law9;[exact (NG i I)| |exact Lt]. destruct i as [|j];[discriminate|]. cbn [belowA]. intro C. exact (gone_off _ _ _ C (NG (S j) I)).
Qed.
Lemma carries9 i : i+5<=ka -> carryL ka m i=true -> carryOK n m i.
Proof. intros I C. apply carry9;[exact I| |exact C]. intro G. apply (NG i I). do 4 right. exact G. Qed.
Variables CR QE : nat.
Hypothesis Late : CR<S QE.
Hypothesis Gz : lin3xf3_ofree.growthO (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>(Z.of_nat (Mj j)+1)%Z).
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
Theorem rows_off9 : rowsGivenM n m CR QE (fun B B1=>B1=B) (fun _=>True).
Proof. exact (rows_ofL n m c (carryL ka m) K Lf Lim Tp NT CM Ti laws9 carries9 CR QE Late Gz Room). Qed.
Theorem bumped_off9 : lin3yb1_own.rootC ka=4*m+15 -> (lin3yb1_root.rootX ka<=15*4^Z.of_nat (upperP ka))%Z -> ~goneAt ka m 0 ->
 rowsGivenM n m CR QE (lin3xy2_low.visitedMap (Pnx (upperP ka)) (lin3e570_row.rowIn (lin3e41_fin.d3K ka 0 0 0) amK (S m))) (fun f=>f=FE).
Proof.
 intros EC X15 Ng. apply (bumped_ofL n m c (carryL ka m) K Lf Lim Tp NT CM Ti laws9 carries9 CR QE Late Gz Room);[|exact (lin3yb7_w_xy1_kind2.four_two n m c K Lim Tp NT CM EC X15)].
 apply law9;[exact (NG 0 ltac:(lia))|intros _;exact Ng|]. change (D 0) with (S m). lia.
Qed.
End Kind.

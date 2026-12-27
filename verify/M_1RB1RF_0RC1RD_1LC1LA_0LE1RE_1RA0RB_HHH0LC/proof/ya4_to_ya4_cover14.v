(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e38_to_e772_index e445_to_i49_final e450_to_xi2_site e565_to_exv_law
 e648_to_x93_return e649_to_ya6_rows ex1_to_ya1_cond ex7_to_ya4_car2 exv_to_yb1_paid f17_to_h93_rows w22_to_xh1_guard x12_to_yb7_date xi2_to_xu0_walk
 xs7_to_xw4_visit xv4_to_ya4_high0 xw1_to_xx7_cover xw9_eight_to_top xx7_to_xy4_state xy4_to_zh5_dates xy6_prod_to_prod xy6_to_ya4_cover11
 xz3_to_ya4_up2 ya4_to_ya4_wide1 ya4_to_ze2_short.
From L3 Require lin3ya4_list1.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.

Module lin3yb8_cover.
(* The roots of the child: every root is a lin3ya4_seed0.RootAt, or the root that walks row two once more (C = 3 mod 4, 15 A <= 352 X). *)
Import lin3r_rules lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lcover
 lin3xx7_state lin3xw1_cover lin3ya4_cover6.
Local Notation wideRow := lin3xy4_gate.wideRow.
Local Opaque lin3e671_law.rootDate.
Section Kid.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (lin3e223_place.upperP k).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 1<=z.
Let Z1 : 1<=z := Z2.
Hypothesis K4 : k mod 4=0.
Let K : 7<=k. Proof. clear -Kz. lia. Qed.
Lemma wide_row j : j+5<=k -> lin3ya4_cover10.wide_carry k j -> wideRow k j.
Proof.
 intros J ((Jm & M4 & Cap & _) & Ch). pose proof (lin3xy6_cover.low_not n0 z Kz Z2 K4) as Low.
 assert (Ev:rU k j mod 2=0) by (clear -M4;pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);pose proof (Nat.mod_upper_bound (rU k j) 2 ltac:(lia));lia).
 pose proof (zero_low k j (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(clear -J;lia) (lin3xv6_cover.c24 n0 z Kz) (fun i Q=>Low i ltac:(clear -Q J;lia))) as Z0. pose proof (Low j J) as U.
 split;[|exact (conj M4 Ch)].
 exact (lin3xy6_rows.even_row k j K ltac:(clear -J;lia) U Jm (saved_pos k j (rM k j-1) (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(clear -J;lia) ltac:(clear -U Jm;lia) Z0) Ev Cap).
Qed.
(* The roots: any marker, or the root that walks row two once more *)
Theorem roots : (exists u m B f lo,lin3ya4_seed0.RootAt n0 u m B f lo) \/ (C mod 4=3 /\ (15*(12*Z.of_nat P+16+4*lin3x05_guard.contact k)<=352*4^Z.of_nat P)%Z).
Proof.
 destruct (lin3ya4_cover8.root_kinds8 n0 z Kz Z2 K4) as [(u & B & f & lo & Ra)|[H|T]];[left;do 5 eexists;exact (lin3ya4_seed0.at_any n0 u B f lo Ra)|right;exact H|left;exact (lin3ya4_cover11.low_root n0 z Kz Z2 T)].
Qed.
End Kid.
End lin3yb8_cover.

Module lin3ya4_cover14.
(* The child's step at every level k >= 8, k = 0 mod 4, from the states of its rows.
   Every row has a state lin3ya4_up2.GoodC (old, carrying, or a law: lin3ya4_law0.law_both for the rows over AP), or date + 1 = deadline and it is under
   the toll (lin3xy7_cover.row_short).
   step_short : when every such row has a state lin3ya4_list0.ShortState, the step, for every root; nothing is asked of a row above a carry. child_short
   : the same as a level step. child_target : the level step from lin3ya4_short0.ShortTarget (readings). *)
Import lin3r_rules lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lcover
 lin3xx7_state lin3xw1_cover lin3ya4_cover6.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rD := lin3xu0_row.rD.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation GoodK := lin3xy6_rows.GoodK.
Local Notation wideRow := lin3xy4_gate.wideRow.
Local Notation GoodF := lin3xz3_rows.GoodF.
Local Notation GoodC := lin3ya4_up2.GoodC.
Local Notation RowC := lin3ya4_up2.RowC.
Local Notation conv1 := lin3ya4_up2.conv1.
Local Notation row_short := lin3xy7_cover.row_short.
Local Opaque lin3e671_law.rootDate.
Section Kid.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation P := (lin3e223_place.upperP k).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 1<=z.
Let Z1 : 1<=z := Z2.
Hypothesis K4 : k mod 4=0.
Let K : 7<=k. Proof. clear -Kz. lia. Qed.
(* Every row: a state of lin3ya4_up2.GoodC, or it is one short of its deadline and under the toll *)
Lemma state_C j : j+5<=k -> (exists st,GoodC k j st) \/ row_short k j.
Proof.
 intro J. pose proof (lin3xv6_cover.c24 n0 z Kz) as C2. pose proof (lin3xy6_cover.low_not n0 z Kz Z2 K4) as Low. assert (H:forall i,j=S i -> 13<=rU k i) by (intros i E;apply Low;lia).
 assert (Old1:forall st,GoodK k j st -> exists st0,GoodC k j st0) by (intros st G;exists st;exact (lin3ya4_up2.good_old k j st K ltac:(clear -J;lia) (or_introl G))).
 assert (Sh:S (rU k j)=rM k j -> (price k j<rowToll k j)%Z -> row_short k j).
 { intros E Pt. split;[|exact (conj E Pt)]. destruct (Nat.le_gt_cases 3 j) as [G|G];[exact G|exfalso]. exact (proj1 (Z.lt_nge _ _) Pt (lin3xy7_cover.not_short k j ltac:(clear -Kz Z2;lia) J G E)). }
 destruct (fact_ofE k j (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia) C2 H) as [A|[A|[A|[A|[A|F]]]]].
 - exfalso. pose proof (Low j J). unfold row_low in A. lia.
 - destruct (missL_form k j A) as ((Lo & Pt) & _). pose proof (proj1 (proj1 A)) as Lt. destruct (Nat.eq_dec (S (rU k j)) (rM k j)) as [E|E];[right;exact (Sh E Pt)|left].
   assert (Jm:S (rU k j)<rM k j) by (clear -Lt E;lia). pose proof (Low j J) as U.
   pose proof (zero_low k j (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(clear -J;lia) C2 (fun i Q=>Low i ltac:(clear -Q J;lia))) as Z0.
   destruct (lin3ya4_law0.law_both k j K J Jm (saved_pos k j (rM k j-1) (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(clear -J;lia) ltac:(clear -U Jm;lia) Z0) Lo Pt) as (Sl & f & Lf & F3 & Ch & Rc).
   exists (Law Sl f). exact (conj (conj (conj U (conj Lf F3)) Ch) Rc).
 - right. destruct A as (E & Cp). apply (Sh E). exact (Z.le_lt_trans _ _ _ Cp (lin3xy0_row.toll_ap k j (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(clear -J;lia))).
 - left. pose proof A as (Jm & M & Cap & Hi). destruct (lin3xy6_rows.low_state k j K ltac:(lia) C2 H (Low j J) Jm ltac:(pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);pose proof (Nat.mod_upper_bound (rU k j) 2 ltac:(lia));lia) Cap Hi (or_introl M)) as (st & G & _).
   exact (Old1 st G).
 - left. destruct (Z_lt_le_dec (352*top k j) (15*lin3e772_index.chargeAt (dP (rD k j)) (price k j))) as [L|L].
   + destruct (lin3ya4_high3.high_state k j K ltac:(clear -J;lia) C2 H (Low j J) A L) as (Sl & f & G). exact (Old1 _ G).
   + exists (Old (Reg Carry)). apply (lin3ya4_up2.good_old k j _ K ltac:(clear -J;lia)). right. exact (conj (lin3yb8_cover.wide_row n0 z Kz Z2 K4 j J (conj A L)) eq_refl).
 - left. exact (Old1 _ (lin3xy6_rows.good_old k j F)).
Qed.
Local Notation roots := (lin3yb8_cover.roots n0 z Kz Z2 K4).
Theorem carry_two S1 : lin3ya4_list1.CleanC n0 z S1 -> wideRow k 0 -> lin3xz1_pass.Raises k 1 (S1 1) -> lin3ya4_list0.Walked k 1 true lin3f27_link.FE (S1 1) -> lin3xy6_prod.Step n0 z.
Proof.
 intros Cl Wd Rz Rs.
 pose proof (lin3xy1_near.two_far k ltac:(clear -Kz Z2;lia)) as Far. destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _).
 assert (Sp:forall b T,lin3xz1_state.xrowsB k 1 b (lin3xz1_grow.rowsX k S1 1 (2+z)) T=lin3xz1_state.xrowB k 1 b (S1 1) (lin3xz1_state.xrowsB k 2 (lin3xz1_state.xCarry (S1 1)) (lin3xz1_grow.rowsX k S1 2 (S z)) T)) by (intros b T;change (2+z) with (S (S z));rewrite lin3xz1_grow.rowsX_S;reflexivity).
 destruct (lin3ya4_cover8.rear_all n0 z Kz K4) as (hh & cb & (Sz & TD & Law & Stop)). destruct roots as [(u & m & B & f & lo & Ra)|(M & H)].
 - refine (lin3ya4_list1.step_C n0 z Kz Z2 S1 Cl K4 _ _ hh cb (lin3zg_head.overT k u m B (rowsRuns [rowV k 0 false Carry]) TD) _ 22%Z _ true ltac:(lia) Sz (le_n _) Rs _ (lin3ya4_wide1.head_carryB n0 z Kz Z2 u m lo B f Ra TD hh cb (proj1 Sz) (Stop _ _ (proj1 (proj2 Ra))) Cq Wd Far)).
   intros X0 mid Bt. rewrite Sp in Bt. destruct (lin3ya4_up2.cross_any n0 _ _ mid K Wd Rz Bt) as (m1 & Run1 & At). rewrite <-Sp in At.
   destruct Ra as (_ & _ & RL & _). destruct (RL _ m1 At) as (edge & Go & Site). destruct (Law _ edge Site) as (dst & Run & End).
   exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Go) Run)|exact End].
 - refine (lin3ya4_list1.step_C n0 z Kz Z2 S1 Cl K4 lin3ya4_prop.none lin3ya4_prop.none hh cb (lin3ya4_again1.lateTail n0 (rowsRuns [rowV k 0 true Carry]) TD) _ 22%Z lin3f27_link.FE true ltac:(lia) Sz (le_n _) Rs _ _).
   + intros X0 mid Bt. rewrite Sp in Bt. destruct (lin3ya4_up2.cross_any n0 _ _ mid K Wd Rz Bt) as (m1 & Run1 & At). rewrite <-Sp in At. pose proof (proj1 Wd) as (Ev & _ & _ & _ & Tl & _).
     destruct (lin3ya4_again1.root_again n0 z Kz M H _ _ m1 (lin3ya6_rows.row_again k (lin3xu0_walk.bareSlot k 0) _ (PeanoNat.Nat.lt_le_incl _ _ K) Ev Tl) At) as (edge & Go & Site). destruct (Law _ edge Site) as (dst & Run & End).
     exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Go) Run)|exact End].
   + assert (Sl:lin3ya4_car2.slack k=4*Pnx P+11+rM k 1) by (unfold lin3ya4_car2.slack;change (dP (rD k 1)) with (Pnx (Pnx P));unfold Pnx;lia).
     assert (R1:rM k 1<=finalK k/2).
     { change (rM k 1) with (lin3e565_tail.thirdLength (rU k 0)). unfold lin3e565_tail.thirdLength. change (rM k 0) with (S (finalK k)) in Far. pose proof (Nat.Div0.mul_div_le (rU k 0-9) 4). apply Nat.div_le_lower_bound;lia. }
     exact (lin3ya4_again1.head_again n0 z Kz Z1 M H _ _ _ (lin3ya4_car2.slack k) TD hh cb (proj1 Sz) (Stop _ _ (lin3ya4_again1.sweep_here n0 z Kz M H)) Cq (lin3ya4_wide1.read_late n0 z Kz Z1 M H Wd Far)
      ltac:(rewrite Sl;change (rM k 0) with (S (finalK k)) in *;change (rU k 0) with (lin3e653_start.horizonX k) in *;replace (S (finalK k)-lin3e653_start.horizonX k) with (S (finalK k-lin3e653_start.horizonX k)) by lia;clear -R1;unfold Pnx;lia)).
Qed.
Theorem calm_two sts st : lin3ya4_list1.CleanC n0 z sts -> GoodF k 0 st -> xCarry st=false -> lin3xy6_prod.Step n0 z.
Proof.
 intros Cl G0 Ec. apply (lin3ya4_list1.step_calm n0 z Kz Z2 sts Cl K4). destruct st as [s|Sl f0].
 - destruct (lin3yb8_row.good_calm k 0 _ G0 Ec) as ((_ & Es & GE) & _). destruct (leans_dec k 0) as [L|L].
   + destruct (lin3xy6_head.head_lean n0 z Kz Z2 K4 GE L) as [H|T];[exact H|]. destruct (lin3ya4_cover11.low_root n0 z Kz Z2 T) as (u & m & B & f & lo & Ra).
     exact (lin3xy6_head.from_part n0 z Kz K4 (lin3ya4_three3.part_leanA n0 z Kz Z2 K4 u m lo B f Ra (lin3ya4_cover8.lean_fact n0 GE L) (lin3xz3_head.far2g n0 z Kz Z2))).
   + refine (lin3xy6_head.head_plain n0 z Kz Z2 K4 (proj1 (proj2 GE) L) _). intro Kc. rewrite (kindE_reg k 0 L),Kc in Es. rewrite Es in Ec. discriminate Ec.
 - apply (lin3xy6_head.from_part n0 z Kz K4). destruct roots as [(u & m & B & f & lo & Ra)|(M & H)].
   + exact (lin3xz3_head.part_lawF n0 z Kz Z2 u m lo B f Ra Sl f0 G0).
   + exact (lin3xz3_head.part_law_late n0 z Kz Z2 Sl f0 M H G0).
Qed.
(* The step, when every row that is one short of its deadline has a state. *)
Definition From k j (st:lin3xz1_state.xstate) : Prop := RowC k j st /\ ((exists st7,GoodC k j st7 /\ st=conv1 k j st7) \/ row_short k j).
Theorem step_short : (forall j,j+5<=k -> row_short k j -> lin3ya4_list0.ShortState k j) -> lin3xy6_prod.Step n0 z.
Proof.
 intro Sh. assert (K9:8<=k) by (clear -Kz Z2;lia). pose proof (lin3xw9_top.top_dates k K9) as D.
 assert (One:forall j,j+5<=k -> exists st,From k j st).
 { intros j J. destruct (state_C j J) as [(st & G)|S1];[exists (conv1 k j st);split;[exact (lin3ya4_up2.row_C n0 j st K J G)|left;exists st;exact (conj G eq_refl)]|].
   destruct (lin3ya4_up2.short_C n0 j K J (proj1 (proj2 S1)) (Sh j J S1)) as (st & R). exists st. exact (conj R (or_intror S1)). }
 assert (All:forall len,len<=3+z -> exists sts,forall i,i<len -> From k i (sts i)).
 { induction len as [|len IH];intro Ln;[exists (fun _:nat=>lin3xz1_state.Old Lean);intros i I;lia|]. destruct (IH ltac:(lia)) as (sts & G). destruct (One len ltac:(lia)) as (st & H).
   exists (fun i=>if Nat.eqb i len then st else sts i). intros i I. destruct (Nat.eqb_spec i len) as [->|Ne];[exact H|exact (G i ltac:(lia))]. }
 destruct (All (3+z) (le_n _)) as (sts & G). clear All One Sh.
 assert (Tp:forall i,z<=i<3+z -> rU k i mod 4<>0 /\ S (rU k i)<>rM k i).
 { destruct (Nat.eq_dec z 1) as [Ez|Nz].
   - assert (E8:k=8) by (clear -Kz Ez;lia). destruct lin3xw9_top.dates8 as (D0 & D1 & D2). destruct D as (_ & _ & D3 & _ & D4). rewrite E8 in *. replace (8-5) with 3 in D3,D4 by lia.
     intros i I. assert (Q:i=1 \/ i=2 \/ i=3) by (clear -I Ez;lia). destruct Q as [->|[->| ->]].
     + rewrite lin3xw9_eight.rM_S,D0,D1. split;discriminate.
     + rewrite lin3xw9_eight.rM_S,D1,D2. split;discriminate.
     + split;[rewrite D3;discriminate|rewrite D4;clear;lia].
   - destruct (lin3xw3_top.top_values k ltac:(lia) (lin3xw9_top.natlow k ltac:(lia)) (lin3xw9_top.nat_up k ltac:(clear -Kz Nz Z2;lia))) as (_ & E7 & M7 & E6 & M6 & E5 & M5).
 replace (k-7) with z in * by (clear -Kz;lia). replace (k-6) with (S z) in * by (clear -Kz;lia). replace (k-5) with (S (S z)) in * by (clear -Kz;lia).
     intros i I. assert (Q:i=z \/ i=S z \/ i=S (S z)) by lia. destruct Q as [->|[->| ->]];[rewrite E7,M7|rewrite E6,M6|rewrite E5,M5];split;discriminate. }
 assert (N:forall i,lin3xz1_state.xCarry (sts i)=true -> i<3+z -> S i<=z).
 { intros i E I. destruct (Nat.le_gt_cases z i) as [L|L];[exfalso|exact L]. exact (proj1 (Tp i ltac:(lia)) (proj2 (proj2 (proj2 (proj1 (G i I)))) E)). }
 assert (Cl:lin3ya4_list1.CleanC n0 z sts).
 { split;[intros i I;destruct (G i ltac:(lia)) as ((F & Ok & _) & _);exact (conj F Ok)|]. split;[exact N|]. split.
   - intros j J E. pose proof (N j E ltac:(lia)) as Lo. exact (lin3ya4_up2.carry_C n0 j sts K9 ltac:(lia) (proj1 (G j ltac:(lia))) E (proj1 (G (S j) ltac:(lia)))).
   - apply (lin3ya4_up2.last_C k z sts Kz Z1);[|exact N|exact D].
     intros i I. destruct (G i ltac:(lia)) as (_ & [(st & (Gd & _) & E)|(_ & Q & _)]);[exists st;exact (conj Gd E)|exfalso;pose proof (proj2 (Tp i I));lia]. }
 destruct (G 0 ltac:(lia)) as (R0 & [(st & Gd & E0)|(Q & _)]);[|exfalso;lia].
 destruct (xCarry st) eqn:Ec;[|exact (calm_two sts st Cl (proj1 Gd) Ec)].
 destruct (lin3ya4_up2.carry_C n0 0 sts K9 ltac:(lia) R0 ltac:(rewrite E0,lin3ya4_up2.conv1_carry;exact Ec) (proj1 (G 1 ltac:(lia)))) as (Rz & Wk).
 specialize (Wk false lin3f27_link.FE). rewrite E0,lin3ya4_up2.conv1_next,(carry_is _ Ec) in Wk. exact (carry_two sts Cl (lin3xz3_rows.carry_F n0 0 st (proj1 Gd) Ec) Rz Wk).
Qed.
End Kid.
Theorem kid_short n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=0 -> (forall j,j+5<=level (S n0) -> row_short (level (S n0)) j -> lin3ya4_list0.ShortState (level (S n0)) j) -> lin3ya1_cond.kidStep n0 z.
Proof.
 intros Kz Z2 K4 Sh src Start En. destruct (step_short n0 z Kz Z2 K4 Sh src Start En) as (dst & Run & Le). exists dst. split;[exact Run|exact (lin3ya0_free.seam_old (S n0) z dst Le)].
Qed.
(* The level step from a state for every row that is one short of its deadline. *)
Theorem child_short k : 8<=k -> k mod 4=0 -> (forall j,j+5<=k -> row_short k j -> lin3ya4_list0.ShortState k j) -> lin3ex1_levels.stepAt k.
Proof.
 intros K K4 Sh. assert (E:level (S (k-5))=k) by (unfold level;clear -K;lia).
 exact (lin3ya1_cond.kid_stepAt k K K4 (kid_short (k-5) (k-7) ltac:(rewrite E;clear -K;lia) ltac:(clear -K;lia) ltac:(rewrite E;exact K4) ltac:(rewrite E;exact Sh))).
Qed.
(* The level step from readings (lin3ya4_short0.ShortTarget). *)
Theorem child_target : lin3ya4_short0.ShortTarget -> forall k,8<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k.
Proof.
 intros T k K K4. apply (child_short k K K4). intros j J (J3 & Ed & Pt). apply (lin3ya4_short0.short_state k j ltac:(lia) J ltac:(lia) Ed). exact (T k j K K4 J3 J Ed Pt).
Qed.
End lin3ya4_cover14.

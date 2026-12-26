(* lin3ya4_cover14 (stage lin3ya4; work/lin3ya4/gen_cover14.py joins the hand-written parts with calm_two of lin3xz3_cover and carry_two): THE CHILD COVER WITH GAP_short AS ITS ONLY GAP.
   state_C    : every row has a state lin3ya4_up2.GoodC (old, carrying, or a law: lin3ya4_law0.law_both for the rows over AP), or date + 1 = deadline and it is under the toll (lin3xy7_cover.row_short).
   step_short : when every such row has a state lin3ya4_list0.ShortState, the step, for every root;   nothing is asked of a row above a carry.
   child_short: THE EXCHANGE for GAP_short;   child_target : from lin3ya4_short0.ShortTarget (readings), every child level k >= 9.
   KIDGAP14 = GAP_short.   child_step14 : NOTHING ASSUMED.   gap14_F : KIDGAP14 implies lin3xz3_cover.KIDGAP13.
   No level cap, no number test as a premise.  It does not say that a level in a gap fails, nor that the machine never halts. *)
From L3 Require lin3ya4_list0 lin3ya4_list1 lin3ya4_up2 lin3ya4_law0 lin3ya4_short0 lin3xz3_cover lin3xz1_state lin3xz1_grow lin3xw3_top lin3xy0_row lin3yb8_cover lin3xz3_rows lin3xz3_head lin3yb8_row lin3ya4_cover11 lin3ya4_again1 lin3ya4_car2 lin3ya6_rows.
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3ya4_cover8 lin3ya4_cover10 lin3ya4_seed1 lin3xy7_cover lin3f27_fold lin3ya4_prop lin3e668_law lin3ya4_wide1 lin3xy4_gate lin3xy6_cover lin3xy6_rows lin3xy6_prod lin3xy6_head lin3ya4_prod lin3ya1_cond lin3ex1_levels lin3ya0_width lin3ya0_free lin3xy1_near lin3e772_index lin3xx7_grow lin3f27_link lin3e223_place.
From Coq Require Import List Arith Lia ZArith.
From L3 Require Import lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lcover lin3xx7_state lin3xw1_cover lin3ya4_cover6.
Import ListNotations.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rD := lin3xu0_row.rD.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation GoodK := lin3xy6_rows.GoodK.
Local Notation lowRoot8 := lin3ya4_cover8.lowRoot8.
Local Notation rowsX := lin3xx7_grow.rowsX.
Local Opaque lin3e671_law.rootDate.
Local Notation KIDROWS10 := lin3ya4_cover10.KIDROWS10.
Local Notation wide_carry := lin3ya4_cover10.wide_carry.
Local Notation wideRow := lin3xy4_gate.wideRow.
Local Notation GoodF := lin3xz3_rows.GoodF.
Local Notation GoodC := lin3ya4_up2.GoodC.
Local Notation RowC := lin3ya4_up2.RowC.
Local Notation conv1 := lin3ya4_up2.conv1.
Local Notation row_short := lin3xy7_cover.row_short.
Section Kid.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (lin3e223_place.upperP k).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 2<=z.
Let Z1 : 1<=z := Nat.le_trans _ _ _ (Nat.le_succ_diag_r 1) Z2.
Hypothesis K4 : k mod 4=0.
Let K : 7<=k. Proof. clear -Kz. lia. Qed.
(* EVERY ROW: a state of lin3ya4_up2.GoodC, or it is one short of its deadline and under the toll *)
Lemma state_C j : j+5<=k -> (exists st,GoodC k j st) \/ row_short k j.
Proof.
 intro J. pose proof (lin3xv6_cover.c24 n0 z Kz) as C2. pose proof (lin3xy6_cover.low_not n0 z Kz Z2 K4) as Low. assert (H:forall i,j=S i -> 13<=rU k i) by (intros i E;apply Low;lia).
 assert (Old1:forall st,GoodK k j st -> exists st0,GoodC k j st0) by (intros st G;exists st;exact (lin3ya4_up2.good_old k j st K ltac:(clear -J;lia) (or_introl G))).
 assert (Sh:S (rU k j)=rM k j -> (price k j<rowToll k j)%Z -> row_short k j).
 { intros E Pt. split;[|exact (conj E Pt)]. destruct (Nat.le_gt_cases 3 j) as [G|G];[exact G|exfalso]. exact (proj1 (Z.lt_nge _ _) Pt (lin3xy7_cover.not_short k j ltac:(clear -Kz Z2;lia) J G E)). }
 destruct (fact_ofE k j K ltac:(lia) C2 H) as [A|[A|[A|[A|[A|F]]]]].
 - exfalso. pose proof (Low j J). unfold row_low in A. lia.
 - destruct (missL_form k j A) as ((Lo & Pt) & _). pose proof (proj1 (proj1 A)) as Lt. destruct (Nat.eq_dec (S (rU k j)) (rM k j)) as [E|E];[right;exact (Sh E Pt)|left].
   assert (Jm:S (rU k j)<rM k j) by (clear -Lt E;lia). pose proof (Low j J) as U.
   pose proof (zero_low k j K ltac:(clear -J;lia) C2 (fun i Q=>Low i ltac:(clear -Q J;lia))) as Z0.
   destruct (lin3ya4_law0.law_both k j K J Jm (saved_pos k j (rM k j-1) K ltac:(clear -J;lia) ltac:(clear -U Jm;lia) Z0) Lo Pt) as (Sl & f & Lf & F3 & Ch & Rc).
   exists (Law Sl f). exact (conj (conj (conj U (conj Lf F3)) Ch) Rc).
 - right. destruct A as (E & Cp). apply (Sh E). exact (Z.le_lt_trans _ _ _ Cp (lin3xy0_row.toll_ap k j K ltac:(clear -J;lia))).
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
 - refine (lin3ya4_list1.step_C n0 z Kz Z2 S1 Cl K4 _ _ hh cb (lin3ya4_seed1.overT k u m B (rowsRuns [rowV k 0 false Carry]) TD) _ 22%Z _ true ltac:(lia) Sz (le_n _) Rs _ (lin3ya4_seed1.head_carryB n0 z Kz Z2 u m lo B f Ra TD hh cb (proj1 Sz) (Stop _ _ (proj1 (proj2 Ra))) Cq Wd Far)).
   intros X0 mid Bt. rewrite Sp in Bt. destruct (lin3ya4_up2.cross_any n0 _ _ mid K Wd Rz Bt) as (m1 & Run1 & At). rewrite <-Sp in At.
   destruct Ra as (_ & _ & RL & _). destruct (RL _ m1 At) as (edge & Go & Site). destruct (Law _ edge Site) as (dst & Run & End).
   exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Go) Run)|exact End].
 - refine (lin3ya4_list1.step_C n0 z Kz Z2 S1 Cl K4 lin3ya4_prop.none lin3ya4_prop.none hh cb (lin3ya4_again1.lateTail n0 (rowsRuns [rowV k 0 true Carry]) TD) _ 22%Z lin3f27_link.FE true ltac:(lia) Sz (le_n _) Rs _ _).
   + intros X0 mid Bt. rewrite Sp in Bt. destruct (lin3ya4_up2.cross_any n0 _ _ mid K Wd Rz Bt) as (m1 & Run1 & At). rewrite <-Sp in At. pose proof (proj1 Wd) as (Ev & _ & _ & _ & Tl & _).
     destruct (lin3ya4_again1.root_again n0 z Kz M H _ _ m1 (lin3ya6_rows.row_again k (lin3xu0_walk.bareSlot k 0) _ K Ev Tl) At) as (edge & Go & Site). destruct (Law _ edge Site) as (dst & Run & End).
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
     exact (lin3xy6_head.from_part n0 z Kz K4 (lin3ya4_seed1.part_leanA n0 z Kz Z2 u m lo B f Ra (lin3ya4_cover8.lean_fact n0 GE L))).
   + refine (lin3xy6_head.head_plain n0 z Kz Z2 K4 (proj1 (proj2 GE) L) _). intro Kc. rewrite (kindE_reg k 0 L),Kc in Es. rewrite Es in Ec. discriminate Ec.
 - apply (lin3xy6_head.from_part n0 z Kz K4). destruct roots as [(u & m & B & f & lo & Ra)|(M & H)].
   + exact (lin3xz3_head.part_lawF n0 z Kz Z2 u m lo B f Ra Sl f0 G0).
   + exact (lin3xz3_head.part_law_late n0 z Kz Z2 Sl f0 M H G0).
Qed.
(* THE STEP, when every row of GAP_short has a state *)
Definition From k j (st:lin3xz1_state.xstate) : Prop := RowC k j st /\ ((exists st7,GoodC k j st7 /\ st=conv1 k j st7) \/ row_short k j).
Theorem step_short : (forall j,j+5<=k -> row_short k j -> lin3ya4_list0.ShortState k j) -> lin3xy6_prod.Step n0 z.
Proof.
 intro Sh. assert (K9:9<=k) by (clear -Kz Z2;lia). pose proof (lin3xw9_top.top_dates k K9) as D.
 assert (One:forall j,j+5<=k -> exists st,From k j st).
 { intros j J. destruct (state_C j J) as [(st & G)|S1];[exists (conv1 k j st);split;[exact (lin3ya4_up2.row_C n0 j st K J G)|left;exists st;exact (conj G eq_refl)]|].
   destruct (lin3ya4_up2.short_C n0 j K J (proj1 (proj2 S1)) (Sh j J S1)) as (st & R). exists st. exact (conj R (or_intror S1)). }
 assert (All:forall len,len<=3+z -> exists sts,forall i,i<len -> From k i (sts i)).
 { induction len as [|len IH];intro Ln;[exists (fun _:nat=>lin3xz1_state.Old Lean);intros i I;lia|]. destruct (IH ltac:(lia)) as (sts & G). destruct (One len ltac:(lia)) as (st & H).
   exists (fun i=>if Nat.eqb i len then st else sts i). intros i I. destruct (Nat.eqb_spec i len) as [->|Ne];[exact H|exact (G i ltac:(lia))]. }
 destruct (All (3+z) (le_n _)) as (sts & G). clear All One Sh.
 destruct (lin3xw3_top.top_values k ltac:(lia) (lin3xw9_top.natlow k ltac:(lia)) (lin3xw9_top.nat_up k K9)) as (_ & E7 & M7 & E6 & M6 & E5 & M5).
 replace (k-7) with z in * by (clear -Kz;lia). replace (k-6) with (S z) in * by (clear -Kz;lia). replace (k-5) with (S (S z)) in * by (clear -Kz;lia).
 assert (Tp:forall i,z<=i<3+z -> rU k i mod 4<>0 /\ rU k i=rM k i).
 { intros i I. assert (Q:i=z \/ i=S z \/ i=S (S z)) by lia. destruct Q as [->|[->| ->]];[rewrite E7,M7|rewrite E6,M6|rewrite E5,M5];split;first [reflexivity|discriminate]. }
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
Local Existing Instance lin3ya0_width.w1024.
Theorem kid_short n0 z : level (S n0)=z+7 -> 2<=z -> level (S n0) mod 4=0 -> (forall j,j+5<=level (S n0) -> row_short (level (S n0)) j -> lin3ya4_list0.ShortState (level (S n0)) j) -> lin3ya1_cond.kidStep n0 z.
Proof.
 intros Kz Z2 K4 Sh src Start En. destruct (step_short n0 z Kz Z2 K4 Sh src Start En) as (dst & Run & Le). exists dst. split;[exact Run|exact (lin3ya0_free.seam_old (S n0) z dst Le)].
Qed.
(* THE EXCHANGE: a state for every row of GAP_short gives the step at the level *)
Theorem child_short k : 9<=k -> k mod 4=0 -> (forall j,j+5<=k -> row_short k j -> lin3ya4_list0.ShortState k j) -> lin3ex1_levels.stepAt k.
Proof.
 intros K K4 Sh. assert (E:level (S (k-5))=k) by (unfold level;clear -K;lia).
 exact (lin3ya1_cond.kid_stepAt k K K4 (kid_short (k-5) (k-7) ltac:(rewrite E;clear -K;lia) ltac:(clear -K;lia) ltac:(rewrite E;exact K4) ltac:(rewrite E;exact Sh))).
Qed.
Lemma short_dec k len : (exists j,j<len /\ j+5<=k /\ row_short k j) \/ forall j,j<len -> j+5<=k -> ~row_short k j.
Proof.
 induction len as [|len [(j & A & B)|IH]];[right;intros j A;lia|left;exists j;split;[lia|exact B]|].
 destruct (le_dec (len+5) k) as [J|J];[|right;intros j A B;destruct (Nat.eq_dec j len) as [->|Ne];[contradiction|exact (IH j ltac:(lia) B)]].
 assert (Dc:row_short k len \/ ~row_short k len).
 { unfold row_short. destruct (le_dec 3 len) as [A|A];[|right;tauto]. destruct (Nat.eq_dec (S (rU k len)) (rM k len)) as [B|B];[|right;tauto]. destruct (Z_lt_dec (price k len) (rowToll k len)) as [C|C];[left;tauto|right;tauto]. }
 destruct Dc as [S1|S1];[left;exists len;split;[lia|exact (conj J S1)]|right;intros j A B;destruct (Nat.eq_dec j len) as [->|Ne];[exact S1|exact (IH j ltac:(lia) B)]].
Qed.
Definition KIDGAP14 (k:nat) : Prop := lin3xy7_cover.GAP_short k.
Theorem child_step14 k : 9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k \/ KIDGAP14 k.
Proof.
 intros K K4. destruct (short_dec k k) as [(j & _ & J & S1)|No];[right;exists j;exact (conj J S1)|left].
 apply (child_short k K K4). intros j J S1. destruct (No j ltac:(lia) J S1).
Qed.
(* THE ONE PREMISE LEFT, over readings (lin3ya4_short0.ShortTarget) *)
Theorem child_target : lin3ya4_short0.ShortTarget -> forall k,9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k.
Proof.
 intros T k K K4. apply (child_short k K K4). intros j J (J3 & Ed & Pt). apply (lin3ya4_short0.short_state k j ltac:(lia) J ltac:(lia) Ed). exact (T k j K K4 J3 J Ed Pt).
Qed.
(* INSIDE THE OLDER LISTS *)
Theorem gap14_F k : KIDGAP14 k -> lin3xz3_cover.KIDGAP13 k.
Proof. intro G. left. left. exact G. Qed.

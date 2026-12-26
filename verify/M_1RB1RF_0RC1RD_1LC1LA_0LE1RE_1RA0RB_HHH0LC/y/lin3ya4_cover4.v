(* lin3ya4_cover4, by hand (stage lin3ya4): THE CHILD COVER WITH THE OCCUPIED ROOT AT C = 3 mod 4 ENTERED (after lin3ya4_cover3.kid_or_gap3).   X = 4^P, A = 12P+16+4 contact, contact <= AP throughout.
   kid_occ_three : 4 contact <= 23 X: the root walks row two once more, row two read one call later (lin3ya4_occ0.gen_edge);  352 X < 15 A: the ladder, rung 0 up to 26.66 X, the collision cell off lin3xw8b's thin7, rung 1 above 472/15 X.
                   Left: lin3xw8_cover.GAP_occ_three6 (23 X < 4 contact, 15 A <= 352 X) and lin3xw8b_cover.GAP_cell_thin7.
   kid_ladder_one: C = 1 mod 4 with 352 X < 15 A: the same ladder (exit F1).   KID_occ_one is left with 15 A <= 352 X (KID_occ_one_low).
   kid_or_gap4   : NOTHING ASSUMED: the machine's step kidStep, or KIDGAP4.   gap4_sub : at a level k = z+7, KIDGAP4 implies KIDGAP3.
   gap4_false96, gap4_false288 : KIDGAP4 is false at 96 and 288 (lin3ya4_cover3.false96, false288).
   No level cap, no number test as a premise.  Not a statement that the machine never halts, and it does not say that a level in a gap fails. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3ya0_width lin3ya0_free lin3ya1_cond lin3ya1_gaps lin3xw1_two lin3xu0_row lin3ex1_levels lin3x05_guard lin3e223_place lin3e671_law lin3i22_rear lin3v05_end lin3ya8_z_xs4_kid lin3ya8_z_xt2_prod lin3xs6_z_f10_guard lin3xt2_prod lin3e259_index lin3e9_unit lin3e38_sz lin3xv7_root lin3xv7_cover lin3xv7_three lin3xu2_core lin3xu2_seed lin3e772_index lin3e774_residue lin3xw8_cover lin3xw8b_num lin3xw8b_cover lin3f27_link lin3f27_fold lin3ya4_prod lin3ya4_ltwo15 lin3ya4_late lin3ya4_rear0 lin3ya4_rear4 lin3ya4_miss2 lin3ya4_occ0 lin3ya4_occ1.
From Coq Require Import List Arith Lia ZArith.
From L3 Require Import lin3e221_loop lin3xu0_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3xw1_cover lin3ya4_cover2 lin3ya4_cover3.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Notation upperP := lin3e223_place.upperP.
Local Notation AP := lin3e9_unit.AP.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Local Notation A k := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Opaque lin3e671_law.rootDate lin3e9_unit.AP.
Definition KID_occ_one_low (k:nat) : Prop := KID_occ_one k /\ (15*A k<=352*X k)%Z.
Definition KIDROOT4 (k:nat) : Prop := KID_mid_one k \/ KID_occ_one_low k \/ lin3xw8_cover.GAP_occ_three6 k \/ lin3xw8b_cover.GAP_cell_thin7 k \/ KID_miss_thin k.
Definition KIDGAP4 (k:nat) : Prop := KIDSTOP2 k \/ KIDROWS k \/ KIDTWO k \/ KIDROOT4 k.
(* below 472/15 X the contact is under the ceiling AP *)
Lemma cap_low k : 7<=k -> rootDate k mod 2=1 -> (15*A k<=472*X k)%Z -> (contact k<=AP (upperP k))%Z.
Proof.
 intros K Odd H. destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _). pose proof (lin3e38_sz.AP_R _ Rg) as AE. pose proof (lin3e38_sz.L_A _ Rg) as LA. pose proof (lin3e38_sz.A_big _ Rg) as Bg. lia.
Qed.
Theorem gap4_sub k z : k=z+7 -> KIDGAP4 k -> KIDGAP3 k.
Proof.
 intros Kz G. assert (K:7<=k) by lia. unfold KIDGAP4,KIDROOT4 in G. unfold KIDGAP3,KIDROOT3. destruct G as [G|[G|[G|[G|[G|[G|[G|G]]]]]]];try tauto.
 - destruct G as (G & _). tauto.
 - do 5 right. left. destruct G as (M & Lo & Hi). split;[exact M|]. split;[lia|]. exact (cap_low k K (lin3xv7_cover.odd_three _ M) ltac:(pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia));lia)).
 - do 5 right. left. destruct G as (M & (Lo & Hi) & _). split;[exact M|]. split;[pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia));lia|exact (cap_low k K (lin3xv7_cover.odd_three _ M) Hi)].
Qed.
Section Kid.
Context {wdt:lin3ya0_width.Width}.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis K4 : k mod 4=0.
Definition Step : Prop := forall src,c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src -> lin3ya8_z_xs4_kid.lineStep n z src.
(* any root with a law of the line, a reading at the child's digit and a swept root row *)
Theorem step_of_root B f gr : lin3ya4_rear0.RootSweep k (S C) (mk2 C) -> lin3ya8_z_xt2_prod.RootLawG n0 C (lin3xt2_prod.mkG (S C) (mk2 C) B f) -> P+3<=gr<=4*P+13 -> lin3ya4_miss2.readX 0 19 k B f gr ->
 Step \/ lin3ya4_rear4.REARGAP k \/ KIDROWS k \/ KIDTWO k.
Proof.
 intros Sw Ro Gr Rd. pose proof (k7d n0 z Kz) as K. pose proof (lin3ya1_gaps.scale64 k K) as Pk. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _ & Cq & _). unfold KIDTWO.
 destruct (lin3ya4_rear4.rear_cover n z Kz K4 Pk) as [(hh & cb & St)|G];[|right;left;exact G].
 destruct (kid_rows_cover n0 z Kz Z1) as [(G & Rw)|R];[|right;right;left;exact R].
 destruct (kind_dec (kindOf k 0) Carry) as [Cy|Nc];[right;right;right;left;exact (proj1 (kind_carry _ _) Cy)|].
 destruct (Nat.lt_ge_cases (rM k 0) (rU k 0+5)) as [Nr|Far];[right;right;right;right;exact Nr|].
 destruct (lin3xw1_two.two_kid n z Kz G Nc Far) as (mg & fr3 & Mg & Two). left. intros src Start Nx.
 exact (lin3ya4_occ0.gen_sweep n0 z hh cb B f _ mg fr3 src Kz K4 Z1 C12 Cq Sw Ro (lin3ya4_miss2.law_of k B f gr K Gr Rd) ltac:(lia) St Two (Rw _ _ mg fr3 Mg (lin3xw1_two.two_ok k K G Nc Far)) Start Nx).
Qed.
Theorem late_kinds : Good k 0 -> kindOf k 0<>Carry -> rU k 0+5<=rM k 0 -> 16<=C -> C mod 4=3 -> (contact k<=15*X k)%Z -> exists mg fr3,(22<=mg<=23)%Z /\ lin3ya4_late.TwoLate n mg fr3.
Proof.
 intros G Nc Far C16 M X15. pose proof (k7d n0 z Kz) as K.
 assert (Rg:forall v,(22<=21+lin3f27_link.botMg v<=23)%Z) by (intro v;pose proof (lin3f27_fold.botMg_bound v);lia).
 destruct (kindOf k 0) eqn:E.
 - destruct (lin3xw1_two.two_paid k K G Far E) as (St & _ & E5 & Ep & _ & Bg). do 2 eexists. split;[|exact (lin3ya4_ltwo15.tight_late n z Kz C16 M X15 St E5 Ep Bg)]. exact (Rg _).
 - exfalso. unfold kindOf in E. destruct (_ =? _);[discriminate|]. destruct (_ <=? _)%Z;[discriminate|]. destruct (Nat.odd _);[discriminate|]. destruct (_ =? 2);discriminate.
 - exfalso. destruct G as (_ & F & _). rewrite E in F. change (rU k 0=rM k 0) in F. lia.
 - do 2 eexists. split;[|exact (lin3ya4_ltwo15.odd_late n z Kz C16 M X15 (lin3xw1_two.two_odd_of k K G Far E))]. exact (Rg _).
 - do 2 eexists. split;[|exact (lin3ya4_ltwo15.low_late n z Kz C16 M X15 (lin3xw1_two.two_low_of k K G Far E))]. exact (Rg _).
 - exfalso. exact (Nc eq_refl).
Qed.
Theorem kid_edge : C mod 4=3 -> (4*contact k<=23*X k)%Z -> Step \/ lin3ya4_rear4.REARGAP k \/ KIDROWS k \/ KIDTWO k.
Proof.
 intros M H. pose proof (k7d n0 z Kz) as K. pose proof (lin3ya1_gaps.scale64 k K) as Pk. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & C20 & Cq & _). unfold KIDTWO.
 pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as X0.
 destruct (lin3ya4_rear4.rear_cover n z Kz K4 Pk) as [(hh & cb & St)|G];[|right;left;exact G].
 destruct (kid_rows_cover n0 z Kz Z1) as [(G & Rw)|R];[|right;right;left;exact R].
 destruct (kind_dec (kindOf k 0) Carry) as [Cy|Nc];[right;right;right;left;exact (proj1 (kind_carry _ _) Cy)|].
 destruct (Nat.lt_ge_cases (rM k 0) (rU k 0+5)) as [Nr|Far];[right;right;right;right;exact Nr|].
 destruct (late_kinds G Nc Far ltac:(clear -C20;lia) M ltac:(clear -H X0;lia)) as (mg & fr3 & Mg & Two).
 destruct (lin3ya4_occ0.edge_law n0 z Kz M H) as (Hl & Y0 & Y3 & Ro). pose proof (lin3xv7_cover.odd_three _ M) as Odd.
 left. intros src Start Nx.
 exact (lin3ya4_occ0.gen_edge n0 z hh cb (lin3ya4_occ0.edgeB k) mg fr3 src Kz K4 Z1 C12 Cq (lin3ya4_occ0.sweep_occ k K Pk Odd (cap_low k K Odd ltac:(clear -Hl X0;lia))) Ro (lin3ya4_occ0.gap_read k K M Y0 Y3 Hl) St Two
  (Rw _ _ mg fr3 Mg (lin3xw1_two.two_ok k K G Nc Far)) Start Nx).
Qed.
Theorem kid_occ_three : KID_occ_three k -> Step \/ lin3ya4_rear4.REARGAP k \/ KIDROWS k \/ KIDTWO k \/ lin3xw8_cover.GAP_occ_three6 k \/ lin3xw8b_cover.GAP_cell_thin7 k.
Proof.
 intros (M & _ & Cap). pose proof (k7d n0 z Kz) as K. pose proof (lin3ya1_gaps.scale64 k K) as Pk. pose proof (lin3xv7_cover.odd_three _ M) as Odd.
 pose proof (lin3ya4_occ0.sweep_occ k K Pk Odd Cap) as Sw. destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & _ & X3 & _). pose proof (proj1 Rg) as Big.
 assert (R19:lin3xs6_z_f10_guard.rOK 19 /\ lin3xs6_z_f10_guard.rOK (19+1)) by (unfold lin3xs6_z_f10_guard.rOK;lia). destruct R19 as (R0 & R1).
 destruct (Z_le_gt_dec (4*contact k) (23*X k)) as [H|H];[destruct (kid_edge M H);tauto|].
 destruct (Z_le_gt_dec (15*A k) (352*X k)) as [H2|H2];[do 4 right;left;split;[exact M|split;[lia|exact H2]]|].
 assert (Go:forall j,j<=2 -> lin3xu2_core.onStrip P j (contact k) -> lin3ya4_miss2.readX 0 19 k (lin3xv7_root.casB k j) lin3f27_link.FV (4*P+13) -> Step \/ lin3ya4_rear4.REARGAP k \/ KIDROWS k \/ KIDTWO k).
 { intros j J On Rd. destruct (lin3xv7_cover.rung_room n0 z Kz j J) as (J1 & _). exact (step_of_root _ _ (4*P+13) Sw (lin3xv7_root.rung_law n0 j lin3f27_link.FV K Odd J1 Cap On) ltac:(lia) Rd). }
 destruct (lin3xv7_cover.rung_of n0 z Kz Odd Cap ltac:(lia)) as [(Hi & On)|(Hi & On)].
 - destruct (lin3xv7_cover.rung_room n0 z Kz 0 ltac:(lia)) as (J1 & J2).
   destruct (Z_le_gt_dec (150*A k) (3999*X k)) as [H3|H3].
   + assert (W:(150*lin3e772_index.chargeAt P (lin3xu2_core.lowered P 0 (contact k))<=3999*lin3e774_residue.scale P)%Z).
     { assert (E1:lin3xu2_core.lowered P 0 (contact k)=contact k) by (unfold lin3xu2_core.lowered;cbn [lin3xu2_seed.raise];apply Z.sub_0_r). rewrite E1. unfold lin3e772_index.chargeAt. change (X k) with (lin3e774_residue.scale P) in *. lia. }
     destruct (Go 0 ltac:(lia) On (lin3ya4_occ1.rung_three 0 k 19 ltac:(lia) K R0 R1 Cap 0 M J1 J2 On W));tauto.
   + destruct (lin3xw8_cover.rest_facts k K M ltac:(lia) Cap On) as (L & Ne & Res & Up).
     destruct (lin3xw8b_num.pick7 P _ L Ne Res Up) as [T|[R|R]].
     * do 5 right. split;[exact M|]. split;[split;[lia|exact Hi]|exact T].
     * destruct (Go 0 ltac:(lia) On (lin3ya4_occ1.cell_room 0 k 19 ltac:(lia) K R0 R1 Cap M ltac:(lia) On R));tauto.
     * destruct (Go 0 ltac:(lia) On (lin3ya4_occ1.cell_take 0 k 19 ltac:(lia) K R0 R1 Cap M ltac:(lia) On R));tauto.
 - destruct (lin3xv7_cover.rung_room n0 z Kz 1 ltac:(lia)) as (J1 & J2).
   destruct (Go 1 ltac:(lia) On (lin3ya4_occ1.rung_three 0 k 19 ltac:(lia) K R0 R1 Cap 1 M J1 J2 On (lin3xv7_three.rung_low P 1 (contact k) Rg ltac:(lia) X3 Cap On (le_n _))));tauto.
Qed.
Theorem kid_ladder_one : C mod 4=1 -> (contact k<=AP P)%Z -> (352*X k<15*A k)%Z -> Step \/ lin3ya4_rear4.REARGAP k \/ KIDROWS k \/ KIDTWO k.
Proof.
 intros M Cap Lo. pose proof (k7d n0 z Kz) as K. pose proof (lin3ya1_gaps.scale64 k K) as Pk. pose proof (lin3xv7_cover.odd_one _ M) as Odd.
 pose proof (lin3ya4_occ0.sweep_occ k K Pk Odd Cap) as Sw.
 assert (Ex:exists j,j<=2 /\ lin3xu2_core.onStrip P j (contact k)) by (destruct (lin3xv7_cover.rung_of n0 z Kz Odd Cap Lo) as [(_ & O)|(_ & O)];[exists 0|exists 1];(split;[lia|exact O])).
 destruct Ex as (j & J & On). destruct (lin3xv7_cover.rung_room n0 z Kz j J) as (J1 & J2).
 exact (step_of_root _ _ (2*P+6+0) Sw (lin3xv7_root.rung_law n0 j lin3f27_link.F1 K Odd J1 Cap On) ltac:(lia)
  (lin3ya4_occ1.rung_one 0 k 19 ltac:(lia) K ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Cap j M J1 J2 On)).
Qed.
End Kid.
(* AT THE CHAIN'S WIDTH *)
Local Existing Instance lin3ya0_width.w1024.
Theorem kid_or_gap4 n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=0 -> lin3ya1_cond.kidStep n0 z \/ KIDGAP4 (level (S n0)).
Proof.
 intros Kz Z1 K4. destruct (kid_or_gap3 n0 z Kz Z1 K4) as [S|G];[left;exact S|]. set (k:=level (S n0)) in *.
 assert (Seam:Step n0 z -> lin3ya1_cond.kidStep n0 z).
 { intros H src Start En. destruct (H src Start En) as (dst & Run & Le). exists dst. split;[exact Run|exact (lin3ya0_free.seam_old (S n0) z dst Le)]. }
 assert (Old:Step n0 z \/ lin3ya4_rear4.REARGAP k \/ KIDROWS k \/ KIDTWO k -> lin3ya1_cond.kidStep n0 z \/ KIDGAP4 k).
 { unfold KIDGAP4,KIDSTOP2,lin3ya4_rear4.REARGAP. intros [H|H];[left;exact (Seam H)|tauto]. }
 unfold KIDGAP3,KIDROOT3 in G. destruct G as [G|[G|[G|[G|[G|[G|G]]]]]].
 - right. left. exact G.
 - right. right. left. exact G.
 - right. right. right. left. exact G.
 - right. unfold KIDGAP4,KIDROOT4. tauto.
 - destruct (Z_le_gt_dec (15*A k) (352*X k)) as [H|H];[right;unfold KIDGAP4,KIDROOT4,KID_occ_one_low;tauto|].
   destruct G as (M & (_ & Cap) & _). exact (Old (kid_ladder_one n0 z Kz Z1 K4 M Cap (Z.gt_lt _ _ H))).
 - destruct (kid_occ_three n0 z Kz Z1 K4 G) as [H|[H|[H|[H|[H|H]]]]];try (apply Old;fold k in H;tauto);right;unfold KIDGAP4,KIDROOT4;fold k in H;tauto.
 - right. unfold KIDGAP4,KIDROOT4. tauto.
Qed.
Theorem child_step4 k : 9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k \/ KIDGAP4 k.
Proof.
 intros K K4. assert (E:level (S (k-5))=k) by (unfold level;clear -K;lia).
 destruct (kid_or_gap4 (k-5) (k-7) ltac:(rewrite E;clear -K;lia) ltac:(clear -K;lia) ltac:(rewrite E;exact K4)) as [H|H];[left;exact (lin3ya1_cond.kid_stepAt k K K4 H)|right;rewrite E in H;exact H].
Qed.
Theorem gap4_false96 : ~KIDGAP4 96. Proof. intro G. exact (false96 (gap3_sub _ (gap4_sub 96 89 eq_refl G))). Qed.
Theorem gap4_false288 : ~KIDGAP4 288. Proof. intro G. exact (false288 (gap3_sub _ (gap4_sub 288 281 eq_refl G))). Qed.

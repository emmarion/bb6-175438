(* lin3yb5_cover (stage lin3yb5, by hand): THE CHILD, WITH STOP, ROWS AND ROOT AS THREE SEPARATE PARTS; NO CROSSTWO AND NO CROSSFOUR GAP LEFT.
   RowPart n0 z   : what the rows and row two give (lin3ya4_prop.TwoKid and KidRowsG; at a date 3 mod 4 with contact <= 15 X also the late reading TwoLate).   row_part: RowPart, or KIDROWS, or KIDTWO.
   WinKid, WinLate: the root's law: for ANY rear stop (lin3ya4_rear0.RearStop) and any rows of that kind, the machine's step.   They name neither a stop nor a row gap.
   root_win       : every root of lin3xw1_cover.KIDROOT has WinKid or WinLate, or is one of KID_mid_one, GAP_occ_three6, KID_miss_thin.  (One theorem for kid_short, kid_miss, step_of_root, kid_edge, kid_occ_three, kid_ladder_one, kid_low_one.)
   root_step      : root_win with the stop part and the row part as arguments: RearS \/ SG, RowPart \/ RG.
   rear_cover11   : RearStop, or KID_merge_four and rungLeft (from lin3yb3_cover.rear_cover9 and the ladder).
   kid_or_gap11, child_step11 : NOTHING ASSUMED: kidStep / stepAt, or KIDGAP11.   KIDGAP11's only stop gap is KID_merge_four k /\ rungLeft k.
   gap11_final10  : KIDGAP11 k -> lin3xx8_cover.childGapF10 k.   gap11_false96, gap11_false288.
   No level cap, no number test as a premise.  Not a statement that the machine never halts, and it does not say that a level in a gap fails. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3ya0_width lin3ya0_free lin3ya1_cond lin3ya1_gaps lin3xw1_two lin3xu0_row lin3ex1_levels lin3x05_guard lin3e223_place lin3e671_law lin3i22_rear lin3v05_end lin3ya8_z_xs4_kid lin3ya8_z_xt2_prod lin3xs6_z_f10_guard lin3xt2_prod lin3e259_index lin3e9_unit lin3e38_sz lin3xv7_root lin3xv7_cover lin3xv7_three lin3xu2_core lin3xu2_seed lin3e772_index lin3e774_residue lin3xw8_cover lin3xw8b_num lin3xw8b_cover lin3f27_link lin3f27_fold lin3ya4_prod lin3ya4_ltwo15 lin3ya4_late lin3ya4_rear0 lin3ya4_rear4 lin3ya4_miss2 lin3ya4_occ0 lin3ya4_occ1.
From L3 Require lin3ya4_rear5 lin3ya4_miss0 lin3ya4_low0 lin3ya4_prop lin3ya4_genp lin3xv9_cover lin3xx1_cover lin3xx8_cover lin3yb3_cover lin3xw2_cover lin3xw2_num lin3xv1_kid lin3xv1_cover lin3ya1_final lin3ya5_side lin3ya5_cover lin3ya8_z_xu1_kid lin3exk_law.
From Coq Require Import List Arith Lia ZArith.
From L3 Require Import lin3e221_loop lin3xu0_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3xw1_cover lin3ya4_cover2 lin3ya4_cover3 lin3ya4_cover4 lin3ya4_cover5.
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
Local Notation lineStep := lin3ya8_z_xs4_kid.lineStep.
Local Notation RearStop := lin3ya4_rear0.RearStop.
Local Notation StopM := lin3ya8_z_xu1_kid.StopM.
Local Notation rungLeft := lin3xw2_cover.rungLeft.
Local Notation pK := lin3e83_law.pK.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Section Parts.
Context {wdt:lin3ya0_width.Width}.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation Rows := (lin3ya4_genp.KidRowsG n0 z lin3ya4_prop.none lin3ya4_prop.none).
(* THE THREE PARTS *)
Definition RearS : Prop := exists hh cb,RearStop n hh cb.
Definition RowPart : Prop := (exists mg fr3,lin3ya4_prop.TwoKid n mg fr3 /\ Rows mg fr3) /\
 (C mod 4=3 -> (contact k<=15*X k)%Z -> exists mg fr3,lin3ya4_late.TwoLate n mg fr3 /\ Rows mg fr3).
Definition Win (Two:Z->lin3f27_link.front->Prop) : Prop := forall hh cb mg fr3 src,RearStop n hh cb -> Two mg fr3 -> Rows mg fr3 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src -> lineStep n z src.
Definition WinKid : Prop := Win (lin3ya4_prop.TwoKid n).
Definition WinLate : Prop := Win (lin3ya4_late.TwoLate n).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis K4 : k mod 4=0.
(* THE ROWS *)
Theorem row_part : RowPart \/ KIDROWS k \/ KIDTWO k.
Proof.
 pose proof (k7d n0 z Kz) as K. destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & C20 & _ & _). unfold KIDTWO.
 destruct (kid_rows_cover n0 z Kz Z1) as [(G & Rw)|R];[|right;left;exact R].
 destruct (kind_dec (kindOf k 0) Carry) as [Cy|Nc];[right;right;left;exact (proj1 (kind_carry _ _) Cy)|].
 destruct (Nat.lt_ge_cases (rM k 0) (rU k 0+5)) as [Nr|Far];[right;right;right;exact Nr|].
 pose proof (lin3xw1_two.two_ok k K G Nc Far) as Ok. left. split.
 - destruct (lin3xw1_two.two_kid n z Kz G Nc Far) as (mg & fr3 & Mg & Two). exists mg,fr3. exact (conj Two (Rw _ _ mg fr3 Mg Ok)).
 - intros M H. destruct (late_kinds n0 z Kz Z1 K4 G Nc Far ltac:(clear -C20;lia) M H) as (mg & fr3 & Mg & Two). exists mg,fr3. exact (conj Two (Rw _ _ mg fr3 Mg Ok)).
Qed.
(* THE ROOT *)
Theorem win_sweep B f gr : lin3ya4_rear0.RootSweep k (S C) (mk2 C) -> lin3ya8_z_xt2_prod.RootLawG n0 C (lin3xt2_prod.mkG (S C) (mk2 C) B f) -> P+3<=gr<=4*P+13 -> lin3ya4_miss2.readX 0 19 k B f gr -> WinKid.
Proof.
 intros Sw Ro Gr Rd hh cb mg fr3 src St Two Rw Start Nx. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _ & Cq & _).
 exact (lin3ya4_occ0.gen_sweep n0 z hh cb B f _ mg fr3 src Kz K4 Z1 C12 Cq Sw Ro (lin3ya4_miss2.law_of k B f gr (k7d n0 z Kz) Gr Rd) ltac:(lia) St Two Rw Start Nx).
Qed.
Theorem win_short : KID_short_one k -> WinKid.
Proof.
 intros (M & Sh) hh cb mg fr3 src St Two Rw Start Nx. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _ & Cq & _).
 exact (lin3ya4_rear5.gen_short_rear n0 z hh cb mg fr3 src Kz K4 Z1 (lin3ya1_gaps.scale64 k (k7d n0 z Kz)) C12 Cq M Sh St Two Rw Start Nx).
Qed.
Theorem win_miss : KID_miss k -> WinKid \/ KID_miss_thin k.
Proof.
 intros Mi. pose proof (k7d n0 z Kz) as K. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _ & Cq & _).
 assert (Ms:lin3ya4_miss0.missing k) by (destruct Mi as (_ & H);exact H). destruct (lin3xv9_cover.half_room n0 z Kz) as (Hr & Big).
 destruct (lin3ya4_miss2.miss_cover 0 19 n0 ltac:(lia) K Hr ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Ms) as [(B & f & gr & Ro & Gr & Rd)|Th];[|right;exact (conj Mi Th)].
 left. intros hh cb mg fr3 src St Two Rw Start Nx.
 exact (lin3ya4_miss0.gen_left n0 z hh cb B f _ mg fr3 src Kz K4 Z1 (lin3ya1_gaps.scale64 k K) C12 Cq Ms Ro (lin3ya4_miss2.law_of k B f gr K Gr Rd) ltac:(clear -Big;lia) St Two Rw Start Nx).
Qed.
Theorem win_low : C mod 4=1 -> (16*X k<A k)%Z -> (15*A k<=352*X k)%Z -> WinKid.
Proof.
 intros M Lo Hi hh cb mg fr3 src St Two Rw Start Nx. pose proof (k7d n0 z Kz) as K. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _ & Cq & _).
 destruct (lin3ya4_low0.law_low n0 z Kz M Lo Hi) as (X6 & Cap & Ro).
 exact (lin3ya4_occ0.gen_sweep n0 z hh cb _ _ _ mg fr3 src Kz K4 Z1 C12 Cq (lin3ya4_occ0.sweep_occ k K (lin3ya1_gaps.scale64 k K) (lin3xv7_cover.odd_one _ M) Cap) Ro (lin3ya4_low0.read_low k K C12 M X6) ltac:(lia) St Two Rw Start Nx).
Qed.
Theorem win_ladder : C mod 4=1 -> (contact k<=AP P)%Z -> (352*X k<15*A k)%Z -> WinKid.
Proof.
 intros M Cap Lo. pose proof (k7d n0 z Kz) as K. pose proof (lin3xv7_cover.odd_one _ M) as Odd.
 pose proof (lin3ya4_occ0.sweep_occ k K (lin3ya1_gaps.scale64 k K) Odd Cap) as Sw.
 assert (Ex:exists j,j<=2 /\ lin3xu2_core.onStrip P j (contact k)) by (destruct (lin3xv7_cover.rung_of n0 z Kz Odd Cap Lo) as [(_ & O)|(_ & O)];[exists 0|exists 1];(split;[lia|exact O])).
 destruct Ex as (j & J & On). destruct (lin3xv7_cover.rung_room n0 z Kz j J) as (J1 & J2).
 exact (win_sweep _ _ (2*P+6+0) Sw (lin3xv7_root.rung_law n0 j lin3f27_link.F1 K Odd J1 Cap On) ltac:(lia)
  (lin3ya4_occ1.rung_one 0 k 19 ltac:(lia) K ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Cap j M J1 J2 On)).
Qed.
Theorem win_edge : C mod 4=3 -> (4*contact k<=23*X k)%Z -> WinLate.
Proof.
 intros M H hh cb mg fr3 src St Two Rw Start Nx. pose proof (k7d n0 z Kz) as K. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _ & Cq & _).
 pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as X0.
 destruct (lin3ya4_occ0.edge_law n0 z Kz M H) as (Hl & Y0 & Y3 & Ro). pose proof (lin3xv7_cover.odd_three _ M) as Odd.
 exact (lin3ya4_occ0.gen_edge n0 z hh cb (lin3ya4_occ0.edgeB k) mg fr3 src Kz K4 Z1 C12 Cq (lin3ya4_occ0.sweep_occ k K (lin3ya1_gaps.scale64 k K) Odd (cap_low k K Odd ltac:(clear -Hl X0;lia))) Ro (lin3ya4_occ0.gap_read k K M Y0 Y3 Hl) St Two Rw Start Nx).
Qed.
Definition RootWin : Prop := WinKid \/ (C mod 4=3 /\ (contact k<=15*X k)%Z /\ WinLate).
Definition KIDROOT11 (k:nat) : Prop := KID_mid_one k \/ lin3xw8_cover.GAP_occ_three6 k \/ KID_miss_thin k.
Theorem win_three : KID_occ_three k -> WinKid \/ (C mod 4=3 /\ (contact k<=15*X k)%Z /\ WinLate) \/ KIDROOT11 k.
Proof.
 unfold KIDROOT11. intros (M & _ & Cap). pose proof (k7d n0 z Kz) as K. pose proof (lin3ya1_gaps.scale64 k K) as Pk. pose proof (lin3xv7_cover.odd_three _ M) as Odd. pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as X0.
 pose proof (lin3ya4_occ0.sweep_occ k K Pk Odd Cap) as Sw. destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & _ & X3 & _). pose proof (proj1 Rg) as Big.
 assert (R19:lin3xs6_z_f10_guard.rOK 19 /\ lin3xs6_z_f10_guard.rOK (19+1)) by (unfold lin3xs6_z_f10_guard.rOK;lia). destruct R19 as (R0 & R1).
 destruct (Z_le_gt_dec (4*contact k) (23*X k)) as [H|H];[right;left;split;[exact M|split;[clear -H X0;lia|exact (win_edge M H)]]|].
 destruct (Z_le_gt_dec (15*A k) (352*X k)) as [H2|H2];[do 3 right;left;split;[exact M|split;[lia|exact H2]]|].
 assert (Go:forall j,j<=2 -> lin3xu2_core.onStrip P j (contact k) -> lin3ya4_miss2.readX 0 19 k (lin3xv7_root.casB k j) lin3f27_link.FV (4*P+13) -> WinKid).
 { intros j J On Rd. destruct (lin3xv7_cover.rung_room n0 z Kz j J) as (J1 & _). exact (win_sweep _ _ (4*P+13) Sw (lin3xv7_root.rung_law n0 j lin3f27_link.FV K Odd J1 Cap On) ltac:(lia) Rd). }
 destruct (lin3xv7_cover.rung_of n0 z Kz Odd Cap ltac:(lia)) as [(Hi & On)|(Hi & On)].
 - destruct (lin3xv7_cover.rung_room n0 z Kz 0 ltac:(lia)) as (J1 & J2).
   destruct (Z_le_gt_dec (150*A k) (3999*X k)) as [H3|H3].
   + assert (W:(150*lin3e772_index.chargeAt P (lin3xu2_core.lowered P 0 (contact k))<=3999*lin3e774_residue.scale P)%Z).
     { assert (E1:lin3xu2_core.lowered P 0 (contact k)=contact k) by (unfold lin3xu2_core.lowered;cbn [lin3xu2_seed.raise];apply Z.sub_0_r). rewrite E1. unfold lin3e772_index.chargeAt. change (X k) with (lin3e774_residue.scale P) in *. lia. }
     left;exact (Go 0 ltac:(lia) On (lin3ya4_occ1.rung_three 0 k 19 ltac:(lia) K R0 R1 Cap 0 M J1 J2 On W)).
   + destruct (lin3xw8_cover.rest_facts k K M ltac:(lia) Cap On) as (L & Ne & Res & Up).
     destruct (lin3xw8b_num.pick7 P _ L Ne Res Up) as [T|[R|R]].
     * exfalso. apply (lin3xx1_cover.cell_thin7_empty k K). split;[exact M|]. split;[split;[lia|exact Hi]|exact T].
     * left;exact (Go 0 ltac:(lia) On (lin3ya4_occ1.cell_room 0 k 19 ltac:(lia) K R0 R1 Cap M ltac:(lia) On R)).
     * left;exact (Go 0 ltac:(lia) On (lin3ya4_occ1.cell_take 0 k 19 ltac:(lia) K R0 R1 Cap M ltac:(lia) On R)).
 - destruct (lin3xv7_cover.rung_room n0 z Kz 1 ltac:(lia)) as (J1 & J2).
   left;exact (Go 1 ltac:(lia) On (lin3ya4_occ1.rung_three 0 k 19 ltac:(lia) K R0 R1 Cap 1 M J1 J2 On (lin3xv7_three.rung_low P 1 (contact k) Rg ltac:(lia) X3 Cap On (le_n _)))).
Qed.
Theorem root_win : KIDROOT k -> RootWin \/ KIDROOT11 k.
Proof.
 unfold KIDROOT,RootWin. intros [G|[G|[G|[G|G]]]].
 - right. left. exact G.
 - left. left. destruct G as (M & (Lo & Cap) & _). destruct (Z_le_gt_dec (15*A k) (352*X k)) as [H|H];[exact (win_low M Lo H)|exact (win_ladder M Cap (Z.gt_lt _ _ H))].
 - left. left. exact (win_short G).
 - pose proof (win_three G). tauto.
 - destruct (win_miss G) as [W|T];[tauto|right;right;right;exact T].
Qed.
(* THE THREE TOGETHER: stop and rows are arguments, with whatever gap they leave *)
Theorem step_parts : RearS -> RowPart -> RootWin -> Step n0 z.
Proof.
 intros (hh & cb & St) ((mg & fr3 & Two & Rw) & Late) [W|(M & H & W)] src Start Nx;[exact (W hh cb mg fr3 src St Two Rw Start Nx)|].
 destruct (Late M H) as (mg' & fr' & Two' & Rw'). exact (W hh cb mg' fr' src St Two' Rw' Start Nx).
Qed.
Theorem root_step (SG RG:Prop) : RearS \/ SG -> RowPart \/ RG -> KIDROOT k -> Step n0 z \/ SG \/ RG \/ KIDROOT11 k.
Proof. intros [St|S] R G;[|tauto]. destruct R as [R|R];[|tauto]. destruct (root_win G) as [W|T];[left;exact (step_parts St R W)|tauto]. Qed.
(* THE STOP *)
Theorem rear_cover11 : RearS \/ (lin3xv1_kid.KID_merge_four k /\ rungLeft k).
Proof.
 pose proof (lin3ya1_gaps.scale64 k (k7d n0 z Kz)) as Pk. destruct (lin3yb3_cover.rear_cover9 n z Kz K4 Pk) as [H|(M & Q)];[left;exact H|].
 destruct (lin3xw2_cover.left_band k Q) as (Lo & Hi). destruct (lin3xw2_cover.band_or_left k (conj Hi Lo)) as [B|B];[left;do 2 eexists;exact (lin3ya1_final.rear_rung n0 z Kz K4 B)|right;exact (conj M B)].
Qed.
End Parts.
(* AT THE CHAIN'S WIDTH *)
Local Existing Instance lin3ya0_width.w1024.
Definition KIDGAP11 (k:nat) : Prop := (lin3xv1_kid.KID_merge_four k /\ rungLeft k) \/ KIDROWS k \/ KIDTWO k \/ KIDROOT11 k.
Theorem kid_or_gap11 n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=0 -> lin3ya1_cond.kidStep n0 z \/ KIDGAP11 (level (S n0)).
Proof.
 intros Kz Z1 K4. set (k:=level (S n0)) in *. unfold KIDGAP11.
 assert (Seam:Step n0 z -> lin3ya1_cond.kidStep n0 z).
 { intros H src Start En. destruct (H src Start En) as (dst & Run & Le). exists dst. split;[exact Run|exact (lin3ya0_free.seam_old (S n0) z dst Le)]. }
 pose proof (lin3xx8_cover.kid_cover10 (S n0) z Kz K4 (lin3ya1_gaps.scale64 k (k7d n0 z Kz))) as St. fold k in St.
 destruct (kid_parts_cover n0 z Kz Z1) as [Pt|G].
 - destruct St as [(hh & cb & St)|G];[left|tauto]. apply Seam. intros src Start En. exact (kid_after_stop n0 z Kz Z1 K4 Pt hh cb src St Start En).
 - unfold KIDGAP in G. fold k in G. destruct G as [G|[G|[G|G]]];[tauto|tauto| |].
   + destruct (root_step n0 z Kz Z1 K4 _ _ (rear_cover11 n0 z Kz K4) (row_part n0 z Kz Z1 K4) G) as [H|H];[left;exact (Seam H)|]. fold k in H. tauto.
   + destruct (pair_step n0 z Kz Z1 K4 G) as [H|[H|H]];[tauto|tauto|]. destruct St as [(hh & cb & St)|St];[left|tauto].
     apply Seam. intros src Start En. exact (H hh cb src St Start En).
Qed.
Theorem child_step11 k : 9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k \/ KIDGAP11 k.
Proof.
 intros K K4. assert (E:level (S (k-5))=k) by (unfold level;clear -K;lia).
 destruct (kid_or_gap11 (k-5) (k-7) ltac:(rewrite E;clear -K;lia) ltac:(clear -K;lia) ltac:(rewrite E;exact K4)) as [H|H];[left;exact (lin3ya1_cond.kid_stepAt k K K4 H)|right;rewrite E in H;exact H].
Qed.
(* INSIDE THE OLDER LISTS *)
Theorem root11_root3 k : 7<=k -> KIDROOT11 k -> KIDROOT3 k.
Proof.
 unfold KIDROOT11,KIDROOT3. intros K [G|[G|G]];[tauto| |tauto]. right. right. left. destruct G as (M & Lo & Hi). split;[exact M|].
 pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia)) as X0. split;[lia|]. exact (cap_low k K (lin3xv7_cover.odd_three _ M) ltac:(lia)).
Qed.
Theorem gap11_final10 k : 7<=k -> KIDGAP11 k -> lin3xx8_cover.childGapF10 k.
Proof.
 intros K G. unfold lin3xx8_cover.childGapF10,lin3xx8_cover.kidStopF10,lin3ya1_final.kidRowF,lin3ya1_final.rowDate. unfold KIDGAP11 in G. destruct G as [G|[G|[G|G]]];[tauto|unfold KIDROWS in G;tauto|tauto|pose proof (root11_root3 k K G);tauto].
Qed.
(* false at two real child levels *)
Theorem gap11_false96 : ~KIDGAP11 96. Proof. intro G. exact (lin3xx8_cover.final10_false96 (gap11_final10 96 ltac:(lia) G)). Qed.
Theorem gap11_false288 : ~KIDGAP11 288. Proof. intro G. exact (lin3xx8_cover.final10_false288 (gap11_final10 288 ltac:(lia) G)). Qed.

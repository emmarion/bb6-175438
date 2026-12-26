(* lin3ya4_cover6, by hand (stage lin3ya4): THE CHILD COVER WITH ROW TWO CARRYING OR LEANING ENTERED, AND WITHOUT THE THIN ROOTS (after lin3ya4_cover5.kid_or_gap5).
   kid_lean  : row two leans (lin3ya6_lcover.leans k 0; any date): lin3ya4_lean1.gen_lean.
   kid_carry : row two unpaid at a date 0 mod 4 under 5.5 X, row three paid: lin3ya4_car4.gen_carry.
   kid_miss_all : any missing root (lin3ya4_fl2.miss_all): KID_miss_thin is gone.   lin3xw8b_cover.GAP_cell_thin7 is empty (lin3xx1_cover.cell_thin7_empty).
   Left of row two : KID_carry_next (row three not paid behind a carry), KID_low_root (a carrying or leaning row two under a root that is not First with its seed gap), KID_two_near.
   Left of the leaning rows : lin3ya6_lcover.GAP_missL and KID_lean_up (a leaning row three or higher).   Left of the root : KID_mid_one, lin3xw8_cover.GAP_occ_three6.
   kid_or_gap6 : NOTHING ASSUMED: the machine's step kidStep, or KIDGAP6.   gap6_sub : at a level k >= 7, KIDGAP6 implies KIDGAP5.   gap6_false96, gap6_false288.
   No level cap, no number test as a premise.  Not a statement that the machine never halts, and it does not say that a level in a gap fails. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3ya0_width lin3ya0_free lin3ya1_cond lin3ya1_gaps lin3ex1_levels lin3x05_shape lin3e223_place lin3e671_law lin3e695_law lin3f18_sweep lin3xu0_row lin3xv2_cover lin3xw8_cover lin3xx1_cover lin3ya4_prod lin3ya4_rear4 lin3ya4_miss0 lin3ya4_fl2 lin3ya4_lean1 lin3ya4_car4 lin3e659_bound lin3e259_index lin3e257_measured lin3e504_hist.
From Coq Require Import List Arith Lia ZArith.
From L3 Require Import lin3e221_loop lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lcover lin3xw1_cover lin3ya4_cover2 lin3ya4_cover3 lin3ya4_cover4 lin3ya4_cover5.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation upperP := lin3e223_place.upperP.
Local Opaque lin3e671_law.rootDate.
Definition KID_lean_up (k:nat) : Prop := exists j,1<=j /\ j+5<=k /\ leans k j.
Definition KID_carry_next (k:nat) : Prop := carriesL k 0 /\ ~paid k 1.
Definition KID_low_root (k:nat) : Prop := (carriesL k 0 \/ leans k 0) /\ ~(lin3e695_law.rootFirst k (rootDate k) /\ lin3f18_sweep.seedGap k).
Definition KIDROWS6 (k:nat) : Prop := GAP_missL k \/ KID_lean_up k \/ GAP_edge k \/ GAP_spent_high k \/ GAP_carry_high k \/ KID_three_even k \/ KID_carry_up k \/ ROWGAP_date k.
Definition KIDTWO6 (k:nat) : Prop := KID_carry_next k \/ KID_low_root k \/ KID_two_near k.
Definition KIDROOT6 (k:nat) : Prop := KID_mid_one k \/ lin3xw8_cover.GAP_occ_three6 k.
Definition KIDGAP6 (k:nat) : Prop := KIDSTOP2 k \/ KIDROWS6 k \/ KIDTWO6 k \/ KIDROOT6 k.
Lemma lean_miss k j : 7<=k -> j+5<=k -> leans k j -> GAP_miss k.
Proof.
 intros K J L. exists j. split;[exact J|]. pose proof L as (Lt & Lo & Hi & _). split;[lia|]. split;[|exact (toll_over k j K ltac:(lia) Hi)].
 pose proof (proj1 (lin3xu0_row.row_reg k j K ltac:(lia))) as Rs. pose proof (lin3h78_wide.ap_form _ Rs) as Ap. unfold top in Lo. lia.
Qed.
Theorem gap6_sub k : 7<=k -> KIDGAP6 k -> KIDGAP5 k.
Proof.
 intros K. unfold KIDGAP6,KIDROWS6,KIDTWO6,KIDROOT6,KIDGAP5,KIDROWS,KIDTWO,KIDROOT5,KID_lean,KID_two_carry.
 intros [G|[[G|[G|G]]|[[G|[G|G]]|G]]];try tauto.
 - right. left. left. destruct G as (j & J & (M & _)). exists j. exact (conj J M).
 - right. left. left. destruct G as (j & _ & J & L). exact (lean_miss k j K J L).
 - right. right. left. left. exact (proj1 (proj1 G)).
 - destruct G as ([G|G] & _);[right;right;left;left;exact (proj1 G)|right;left;left;exact (lean_miss k 0 K ltac:(lia) G)].
Qed.
Section Kid.
Context {wdt:lin3ya0_width.Width}.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis K4 : k mod 4=0.
Lemma root_dec : (lin3e695_law.rootFirst k C /\ lin3f18_sweep.seedGap k) \/ ~(lin3e695_law.rootFirst k C /\ lin3f18_sweep.seedGap k).
Proof.
 destruct (lin3xv2_cover.first_dec k C) as [F|F];[|right;tauto].
 destruct (le_dec (lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) C+2) (lin3e259_index.markerAt 2 C)) as [L|L];[left;split;[exact F|intros _;exact L]|right;intros (_ & S);exact (L (S F))].
Qed.
(* lin3ya6_lcover.all_goodE without its premise on k mod 4 *)
Lemma all_lean len : len+4<=k -> (forall i,i<len -> GoodE k i) \/ GAP_missL k \/ GAP_edge k \/ GAP_spent_high k \/ GAP_carry_high k \/ ROWGAP_date k.
Proof.
 pose proof (k7d n0 z Kz) as K. assert (C2:24<=C) by (pose proof (lin3x05_shape.root_big n z Kz) as B;clear -B;lia). induction len as [|len IH];intro Ln;[left;intros i I;lia|]. destruct (IH ltac:(lia)) as [G|G];[|right;exact G].
 assert (H:forall i,len=S i -> 13<=rU k i) by (intros i ->;exact (proj1 (G i ltac:(lia)))). assert (J:len+5<=k) by lia.
 destruct (fact_ofE k len K ltac:(lia) C2 H) as [A|[A|[A|[A|[A|F]]]]];
  [do 5 right;left;exists len;exact (conj J A)|right;left;exists len;exact (conj J A)|do 2 right;left;exists len;exact (conj J A)|do 3 right;left;exists len;exact (conj J A)|do 4 right;left;exists len;exact (conj J A)|].
 left. intros i I. destruct (Nat.eq_dec i len) as [->|Ne];[exact F|apply G;lia].
Qed.
(* rows two and up good or leaning; rows three and up good, no carry above row three *)
Lemma low_rows : (GoodE k 0 /\ (forall i,1<=i<1+(2+z) -> Good k i) /\ (forall i,2<=i<2+S z -> kindOf k i<>Carry) /\ topDates k) \/ KIDROWS6 k.
Proof.
 pose proof (k7d n0 z Kz) as K. unfold KIDROWS6. destruct (all_lean (3+z) ltac:(clear -Kz;lia)) as [G|G];[|right;tauto]. destruct (kid_none_up n0 z Kz Z1 (S z) ltac:(clear -Kz;lia)) as [N|N];[|right;tauto].
 destruct (dates_dec k) as [D|D];[|right;unfold ROWGAP_date;tauto].
 assert (U:(forall len,len<=2+z -> (forall i,1<=i<1+len -> ~leans k i) \/ KID_lean_up k)).
 { induction len as [|len IH];intro Ln;[left;intros i I;lia|]. destruct (IH ltac:(lia)) as [H|H];[|right;exact H].
   destruct (leans_dec k (1+len)) as [L|L];[right;exists (1+len);split;[lia|split;[lia|exact L]]|]. left. intros i I. destruct (Nat.eq_dec i (1+len)) as [->|Ne];[exact L|exact (H i ltac:(lia))]. }
 destruct (U (2+z) (le_n _)) as [H|H];[|right;tauto]. left. split;[exact (G 0 ltac:(lia))|]. split;[|split;[exact N|exact D]].
 intros i I. exact (proj1 (proj2 (G i ltac:(lia))) (H i I)).
Qed.
Theorem kid_lean : leans k 0 -> Step n0 z \/ lin3ya4_rear4.REARGAP k \/ KIDROWS6 k \/ KIDTWO6 k.
Proof.
 intro L. pose proof (k7d n0 z Kz) as K. pose proof (lin3ya1_gaps.scale64 k K) as Pk. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _ & Cq & _). unfold KIDTWO6.
 destruct (lin3ya4_rear4.rear_cover n z Kz K4 Pk) as [(hh & cb & St)|G];[|right;left;exact G].
 destruct low_rows as [(G0 & G & N & D)|R];[|right;right;left;exact R].
 destruct root_dec as [(F & Sg)|NR];[|right;right;right;right;left;split;[right;exact L|exact NR]].
 destruct (Nat.lt_ge_cases (rM k 0) (rU k 0+5)) as [Nr|Far];[right;right;right;right;right;exact Nr|].
 destruct (kind_dec (kindOf k 1) Spent) as [E1|N1];[|destruct (kind_dec (kindOf k 1) Carry) as [E2|N2]].
 1,2:right;right;left;unfold KIDROWS6;do 5 right;left;unfold KID_three_even.
 1,2:assert (Q:rU k 1<>rM k 1) by (intro Q;pose proof (proj2 (tie_kind k 1) Q) as Q';congruence).
 1,2:assert (T:(price k 1<rowToll k 1)%Z) by (destruct (Z_lt_ge_dec (price k 1) (rowToll k 1)) as [Y|Y];[exact Y|exfalso;pose proof (proj2 (kind_paid k 1) (conj Q (Z.ge_le _ _ Y))) as Q';congruence]).
 1,2:split;[exact Q|split;[exact T|]];destruct (G 1 ltac:(clear;lia)) as (_ & F1 & _);first [rewrite E1 in F1|rewrite E2 in F1];exact (proj1 (proj1 F1)).
 left. intros src Start Nx. destruct G0 as (_ & _ & F0 & _). rewrite (kindE_lean k 0 L) in F0.
 refine (lin3ya4_lean1.gen_lean n0 z Kz Z1 hh cb src K4 Pk C12 Cq F Sg St F0 Far _ N1 D Start Nx).
 intros i I. split;[exact (G i I)|]. destruct (Nat.eq_dec i 1) as [->|Ne];[exact N2|exact (N i ltac:(clear -I Ne;lia))].
Qed.
Theorem kid_carry : ~leans k 0 -> carries k 0 -> Step n0 z \/ lin3ya4_rear4.REARGAP k \/ KIDROWS6 k \/ KIDTWO6 k.
Proof.
 intros L Cy. pose proof (k7d n0 z Kz) as K. pose proof (lin3ya1_gaps.scale64 k K) as Pk. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _ & Cq & _). unfold KIDTWO6. assert (CL:carriesL k 0) by exact (conj Cy L).
 destruct (lin3ya4_rear4.rear_cover n z Kz K4 Pk) as [(hh & cb & St)|G];[|right;left;exact G].
 destruct low_rows as [(G0 & G & N & D)|R];[|right;right;left;exact R].
 destruct root_dec as [(F & Sg)|NR];[|right;right;right;right;left;split;[left;exact CL|exact NR]].
 destruct (Nat.lt_ge_cases (rM k 0) (rU k 0+5)) as [Nr|Far];[right;right;right;right;right;exact Nr|].
 destruct (kind_dec (kindOf k 1) Paid) as [Pd|Np];[|right;right;right;left;split;[exact CL|intro Q;exact (Np (proj2 (kind_paid k 1) Q))]].
 left. intros src Start Nx.  refine (lin3ya4_car4.gen_carry n0 z Kz Z1 hh cb src K4 Pk C12 Cq F Sg St (proj1 (proj2 G0) L) (proj2 (kind_carry k 0) Cy) Far _ Pd D Start Nx).
 intros i I. split;[exact (G i I)|]. destruct (Nat.eq_dec i 1) as [->|Ne];[rewrite Pd;discriminate|exact (N i ltac:(clear -I Ne;lia))].
Qed.
Theorem kid_miss_all : lin3ya4_miss0.missing k -> Step n0 z \/ lin3ya4_rear4.REARGAP k \/ KIDROWS k \/ KIDTWO k.
Proof.
 intro Ms. pose proof (k7d n0 z Kz) as K. pose proof (lin3ya1_gaps.scale64 k K) as Pk.
 destruct (lin3ya4_fl2.miss_all n0 z Kz 0 19 ltac:(clear;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Ms) as (B & f & gr & Ro & Gr & Rd).
 exact (step_of_root n0 z Kz Z1 K4 B f gr (lin3ya4_miss0.sweep_left k K Pk Ms) Ro Gr Rd).
Qed.
(* the older lists in the new names, when row two neither leans nor carries *)
Lemma rows_new : ~leans k 0 -> KIDROWS k -> KIDROWS6 k.
Proof.
 intros L [(j & J & M)|H];[|unfold KIDROWS6;tauto]. destruct (leans_dec k j) as [Y|N];[|left;exists j;exact (conj J (conj M N))].
 right. left. exists j. split;[|exact (conj J Y)]. destruct j as [|j];[contradiction|lia].
Qed.
Theorem cover_low : Step n0 z \/ KIDGAP6 k \/ (~leans k 0 /\ ~carries k 0).
Proof.
 assert (H:forall Q,(Q \/ lin3ya4_rear4.REARGAP k \/ KIDROWS6 k \/ KIDTWO6 k) -> Q \/ KIDGAP6 k) by (intro Q;unfold KIDGAP6,KIDSTOP2,lin3ya4_rear4.REARGAP;tauto).
 destruct (leans_dec k 0) as [L|L];[destruct (H _ (kid_lean L));tauto|]. destruct (kind_dec (kindOf k 0) Carry) as [Cy|N].
 - destruct (H _ (kid_carry L (proj1 (kind_carry k 0) Cy)));tauto.
 - right. right. split;[exact L|intro Cy;exact (N (proj2 (kind_carry k 0) Cy))].
Qed.
End Kid.
(* AT THE CHAIN'S WIDTH *)
Local Existing Instance lin3ya0_width.w1024.
Theorem kid_or_gap6 n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=0 -> lin3ya1_cond.kidStep n0 z \/ KIDGAP6 (level (S n0)).
Proof.
 intros Kz Z1 K4. set (k:=level (S n0)) in *.
 assert (Seam:Step n0 z -> lin3ya1_cond.kidStep n0 z).
 { intros H src Start En. destruct (H src Start En) as (dst & Run & Le). exists dst. split;[exact Run|exact (lin3ya0_free.seam_old (S n0) z dst Le)]. }
 destruct (cover_low n0 z Kz Z1 K4) as [H|[H|(L & Cy)]];[left;exact (Seam H)|right;exact H|]. fold k in L,Cy.
 assert (Two:KIDTWO k -> KIDTWO6 k) by (intros [H|H];[contradiction|right;right;exact H]).
 assert (Rw:KIDROWS k -> KIDROWS6 k) by exact (rows_new n0 z Kz Z1 K4 L).
 destruct (kid_or_gap5 n0 z Kz Z1 K4) as [S|G];[left;exact S|]. fold k in G. unfold KIDGAP5,KIDROOT5 in G. unfold KIDGAP6,KIDROOT6.
 destruct G as [G|[G|[G|[G|[G|[G|G]]]]]];try tauto.
 - exfalso. exact (lin3xx1_cover.cell_thin7_empty k ltac:(clear -Kz;unfold k;lia) G).
 - destruct (kid_miss_all n0 z Kz Z1 K4 (proj1 (proj2 G))) as [H|[H|[H|H]]];fold k in H;[left;exact (Seam H)|unfold KIDSTOP2;unfold lin3ya4_rear4.REARGAP in H;tauto|tauto|tauto].
Qed.
Theorem child_step6 k : 9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k \/ KIDGAP6 k.
Proof.
 intros K K4. assert (E:level (S (k-5))=k) by (unfold level;clear -K;lia).
 destruct (kid_or_gap6 (k-5) (k-7) ltac:(rewrite E;clear -K;lia) ltac:(clear -K;lia) ltac:(rewrite E;exact K4)) as [H|H];[left;exact (lin3ya1_cond.kid_stepAt k K K4 H)|right;rewrite E in H;exact H].
Qed.
Theorem gap6_false96 : ~KIDGAP6 96. Proof. intro G. exact (gap5_false96 (gap6_sub 96 ltac:(lia) G)). Qed.
Theorem gap6_false288 : ~KIDGAP6 288. Proof. intro G. exact (gap5_false288 (gap6_sub 288 ltac:(lia) G)). Qed.

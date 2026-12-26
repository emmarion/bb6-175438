(* lin3ya4_cover7, by hand (stage lin3ya4): THE CHILD COVER JOINED WITH lin3yb5: ONE STOP GAP (KID_merge_four and rungLeft), NO ROOT GAP.
   LowPart    : what a leaning or carrying row two and the rows give: for ANY root of the kind lin3ya4_rt1.RootAny and ANY rear stop, the machine's step.   low_part : LowPart, or a gap of the rows or of row two; it names no stop and no root.
   root_kinds : every root is RootAny, or lowRoot (four kinds, below).   win_any : a RootAny root at date C+1 has lin3yb5_cover.WinKid.
   root_win7  : EVERY root of lin3xw1_cover.KIDROOT has RootWin: KID_mid_one, GAP_occ_three6 and KID_miss_thin are gone.
   lowRoot    : the roots that have no law over any bottom yet, asked only under a leaning or carrying row two (KID_low_root7):  First without its seed gap;  full (toll <= contact);  even with contact <= AP;  C = 3 mod 4 with 15 A <= 352 X (row two walked once more).
   kid_or_gap7, child_step7 : NOTHING ASSUMED: kidStep / stepAt, or KIDGAP7.   gap7_11 : at k >= 7, KIDGAP7 implies lin3yb5_cover.KIDGAP11.   gap7_false96, gap7_false288.
   No level cap, no number test as a premise.  Not a statement that the machine never halts, and it does not say that a level in a gap fails. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3xw9_top lin3e786_switch lin3e38_sz lin3e42_fast lin3ya0_width lin3ya0_free lin3ya1_cond lin3ya1_gaps lin3ex1_levels lin3x05_guard lin3e223_place lin3e671_law lin3e695_law lin3f18_sweep lin3i22_rear lin3v05_end lin3xu0_row lin3xv2_cover lin3xv7_cover lin3xw2_cover lin3xv1_kid lin3ya4_prod lin3ya4_occ0 lin3ya4_rear0 lin3ya4_rt1 lin3ya4_rt2 lin3ya4_rt3 lin3ya6_parts lin3e9_unit lin3e227_upper lin3ya8_z_xs4_kid.
From Coq Require Import List Arith Lia ZArith.
From L3 Require Import lin3e221_loop lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lcover lin3xw1_cover lin3ya4_cover2 lin3ya4_cover3 lin3ya4_cover4 lin3ya4_cover5 lin3ya4_cover6 lin3yb5_cover.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation upperP := lin3e223_place.upperP.
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Local Notation A k := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
Local Notation rootFirst k := (lin3e695_law.rootFirst k (rootDate k)).
Local Opaque lin3e671_law.rootDate lin3e9_unit.AP lin3e227_upper.tollL.
Definition lowRoot (k:nat) : Prop := (rootFirst k /\ ~lin3f18_sweep.seedGap k) \/ (~rootFirst k /\
 ((tollL (upperP k)<=contact k)%Z \/ (rootDate k mod 2=0 /\ (contact k<=AP (upperP k))%Z) \/ (rootDate k mod 4=3 /\ (15*A k<=352*X k)%Z))).
Definition KID_low_root7 (k:nat) : Prop := (carriesL k 0 \/ leans k 0) /\ lowRoot k.
Definition KIDTWO7 (k:nat) : Prop := KID_carry_next k \/ KID_low_root7 k \/ KID_two_near k.
(* lin3ya4_cover6.KIDROWS6 with ROWGAP_date cut to its first half: the dates of the three top rows are a theorem (lin3xw9_top.top_dates, k >= 9) *)
Definition KID_row_low (k:nat) : Prop := exists j,j+5<=k /\ row_low k j.
Definition KIDROWS7 (k:nat) : Prop := GAP_missL k \/ KID_lean_up k \/ GAP_edge k \/ GAP_spent_high k \/ GAP_carry_high k \/ KID_three_even k \/ KID_carry_up k \/ KID_row_low k.
Lemma rows_67 k : 9<=k -> KIDROWS6 k -> KIDROWS7 k.
Proof. intros K. pose proof (lin3xw9_top.top_dates k K) as D. unfold KIDROWS6,KIDROWS7,KID_row_low,ROWGAP_date. tauto. Qed.
Definition KIDGAP7 (k:nat) : Prop := (lin3xv1_kid.KID_merge_four k /\ lin3xw2_cover.rungLeft k) \/ KIDROWS7 k \/ KIDTWO7 k.
Section Kid.
Context {wdt:lin3ya0_width.Width}.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 2<=z.
Let Z1 : 1<=z := Nat.le_trans _ _ _ (Nat.le_succ_diag_r 1) Z2.
Lemma rows_new7 : KIDROWS6 k -> KIDROWS7 k.
Proof. apply rows_67. clear -Kz Z2. lia. Qed.
Hypothesis K4 : k mod 4=0.
(* THE ROOT *)
Definition AnyRoot : Prop := exists u B f lo,lin3ya4_rt1.RootAny n0 u B f lo.
Theorem root_kinds : AnyRoot \/ lowRoot k.
Proof.
 pose proof (k7d n0 z Kz) as K. pose proof (lin3ya1_gaps.scale64 k K) as Pk. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _). unfold lowRoot,AnyRoot.
 destruct (root_dec n0) as [(F & Sg)|N].
 { left. destruct (lin3ya4_rt3.any_first n0 z Kz Pk C12 F Sg) as (f & R). do 4 eexists. exact R. }
 destruct (lin3xv2_cover.first_dec k C) as [F|F];[right;left;split;[exact F|intro Sg;exact (N (conj F Sg))]|].
 destruct (Z_le_gt_dec (tollL P) (contact k)) as [T|T];[tauto|]. destruct (Z_le_gt_dec (contact k) (AP P)) as [XA|XA].
 2:{ left. destruct (lin3ya4_rt3.any_miss n0 z Kz Pk C12 (conj (Z.gt_lt _ _ XA) (Z.gt_lt _ _ T))) as (B & f & R). do 4 eexists. exact R. }
 assert (M:C mod 2=0 \/ C mod 4=1 \/ C mod 4=3) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 4 ltac:(lia));pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 destruct M as [M|[M|M]];[tauto|left;destruct (lin3ya4_rt3.any_one n0 z Kz Pk C12 M XA) as (B & f & R);do 4 eexists;exact R|].
 destruct (Z_le_gt_dec (15*A k) (352*X k)) as [H|H];[tauto|]. left. destruct (lin3ya4_rt3.any_three n0 z Kz Pk C12 M XA ltac:(lia)) as (B & f & R). do 4 eexists. exact R.
Qed.
Theorem win_any B f : lin3ya4_rt1.RootAny n0 (S C) B f (P+3) -> WinKid n0 z.
Proof.
 intros (_ & Sw & L & Rd) hh cb mg fr3 src St Two Rw Start Nx. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _ & Cq & _).
 refine (lin3ya4_occ0.gen_sweep n0 z hh cb B f (4*P+13) mg fr3 src Kz K4 Z1 C12 Cq Sw (lin3ya6_parts.law_old n0 _ L) _ ltac:(lia) St Two Rw Start Nx).
 intros U y e Y Lim Fr. destruct (Rd (lin3e786_switch.secondOut k C U) y e Y Lim Fr) as (o & l & e' & y' & R & M & W & D). exists o,l,e',y'. split;[exact R|]. split;[exact M|]. split;[lia|exact D].
Qed.
Theorem win_edge7 : C mod 4=3 -> (15*A k<=352*X k)%Z -> WinLate n0 z.
Proof.
 intros M H hh cb mg fr3 src St Two Rw Start Nx. pose proof (k7d n0 z Kz) as K. pose proof (lin3ya1_gaps.scale64 k K) as Pk. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _ & Cq & _).
 destruct (lin3ya4_rt3.edge8 n0 z Kz M H) as (Cap & Y0 & Y3 & _ & Ro).
 exact (lin3ya4_occ0.gen_edge n0 z hh cb (lin3ya4_occ0.edgeB k) mg fr3 src Kz K4 Z1 C12 Cq (lin3ya4_occ0.sweep_occ k K Pk (lin3xv7_cover.odd_three _ M) Cap) Ro (lin3ya4_occ0.gap_read k K M Y0 Y3 H) St Two Rw Start Nx).
Qed.
Theorem root_win7 : KIDROOT k -> RootWin n0 z.
Proof.
 intro G. pose proof (k7d n0 z Kz) as K. pose proof (lin3ya1_gaps.scale64 k K) as Pk. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _). pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as X0.
 destruct (root_win n0 z Kz Z1 K4 G) as [W|[T|[T|T]]];[exact W| | |].
 - left. destruct T as (M & Lo & Hi). assert (Cap:(contact k<=AP P)%Z).
   { apply (cap_low k K (lin3xv7_cover.odd_one _ M)). pose proof (lin3e38_sz.A_big P (proj1 (lin3e42_fast.regA_PL k 1 ltac:(lia)))) as Bg. pose proof (lin3e38_sz.n_A P (proj1 (lin3e42_fast.regA_PL k 1 ltac:(lia)))) as Na. clear -Bg Na Hi. lia. }
   destruct (lin3ya4_rt3.any_one n0 z Kz Pk C12 M Cap) as (B & f & R). exact (win_any B f R).
 - right. destruct T as (M & _ & H). split;[exact M|]. split;[clear -H X0;lia|exact (win_edge7 M H)].
 - left. destruct (lin3ya4_rt3.any_miss n0 z Kz Pk C12 (proj2 (proj1 T))) as (B & f & R). exact (win_any B f R).
Qed.
(* ROW TWO LEANING OR CARRYING, WITH THE ROWS: any root of the kind RootAny, any rear stop *)
Definition LowPart : Prop := forall u B f lo hh cb src,lin3ya4_rt1.RootAny n0 u B f lo -> lin3ya4_rear0.RearStop n hh cb ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src -> lin3ya8_z_xs4_kid.lineStep n z src.
Theorem low_part : leans k 0 \/ carries k 0 -> LowPart \/ KIDROWS7 k \/ KID_carry_next k \/ KID_two_near k.
Proof.
 intro Lw. destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _). destruct (low_rows n0 z Kz Z1 K4) as [(G0 & G & N & D)|R];[|right;left;exact (rows_new7 R)].
 destruct (Nat.lt_ge_cases (rM k 0) (rU k 0+5)) as [Nr|Far];[right;right;right;exact Nr|].
 destruct (leans_dec k 0) as [L|L].
 - destruct (kind_dec (kindOf k 1) Spent) as [E1|N1];[|destruct (kind_dec (kindOf k 1) Carry) as [E2|N2]].
   1,2:right;left;unfold KIDROWS7;do 5 right;left;unfold KID_three_even.
   1,2:assert (Q:rU k 1<>rM k 1) by (intro Q;pose proof (proj2 (tie_kind k 1) Q) as Q';congruence).
   1,2:assert (T:(price k 1<rowToll k 1)%Z) by (destruct (Z_lt_ge_dec (price k 1) (rowToll k 1)) as [Y|Y];[exact Y|exfalso;pose proof (proj2 (kind_paid k 1) (conj Q (Z.ge_le _ _ Y))) as Q';congruence]).
   1,2:split;[exact Q|split;[exact T|]];assert (F1:Fact k 1 (kindOf k 1)) by (pose proof (G 1 ltac:(clear;lia)) as Q1;clear -Q1;unfold Good in Q1;tauto);first [rewrite E1 in F1|rewrite E2 in F1];exact (proj1 (proj1 F1)).
   left. intros u B f lo hh cb src Ra St Start Nx. assert (F0:eFact k 0 (kindE k 0)) by (clear -G0;unfold GoodE in G0;tauto). rewrite (kindE_lean k 0 L) in F0.
   refine (lin3ya4_rt1.gen_leanB n0 z Kz Z1 u lo B f Ra hh cb src K4 Cq St F0 Far _ N1 D Start Nx).
   intros i I. split;[exact (G i I)|]. destruct (Nat.eq_dec i 1) as [->|Ne];[exact N2|exact (N i ltac:(clear -I Ne;lia))].
 - assert (Cy:carries k 0) by tauto. destruct (kind_dec (kindOf k 1) Paid) as [Pd|Np];[|right;right;left;split;[exact (conj Cy L)|intro Q;exact (Np (proj2 (kind_paid k 1) Q))]].
   left. intros u B f lo hh cb src Ra St Start Nx.
   refine (lin3ya4_rt2.gen_carryB n0 z Kz Z1 u lo B f Ra hh cb src K4 Cq St ltac:(clear -G0 L;unfold GoodE in G0;tauto) (proj2 (kind_carry k 0) Cy) Far _ Pd D Start Nx).
   intros i I. split;[exact (G i I)|]. destruct (Nat.eq_dec i 1) as [->|Ne];[rewrite Pd;discriminate|exact (N i ltac:(clear -I Ne;lia))].
Qed.
(* stop, root, rows: three arguments, each with whatever gap it leaves *)
Theorem low_step (SG RG TG:Prop) : RearS n0 \/ SG -> LowPart \/ RG -> AnyRoot \/ TG -> Step n0 z \/ SG \/ RG \/ TG.
Proof.
 intros [(hh & cb & St)|S] [L|R] [(u & B & f & lo & Ra)|T];try tauto. left. intros src Start Nx. exact (L u B f lo hh cb src Ra St Start Nx).
Qed.
Theorem cover_low7 : leans k 0 \/ carries k 0 -> Step n0 z \/ KIDGAP7 k.
Proof.
 intro Lw. assert (Lc:carriesL k 0 \/ leans k 0) by (destruct (leans_dec k 0) as [L|L];[right;exact L|left;split;[tauto|exact L]]).
 pose proof (low_step _ _ _ (rear_cover11 n0 z Kz K4) (low_part Lw) root_kinds) as H. unfold KIDGAP7,KIDTWO7,KID_low_root7. tauto.
Qed.
End Kid.
(* AT THE CHAIN'S WIDTH *)
Local Existing Instance lin3ya0_width.w1024.
Theorem kid_or_gap7 n0 z : level (S n0)=z+7 -> 2<=z -> level (S n0) mod 4=0 -> lin3ya1_cond.kidStep n0 z \/ KIDGAP7 (level (S n0)).
Proof.
 intros Kz Z2 K4. assert (Z1:1<=z) by (clear -Z2;lia). set (k:=level (S n0)) in *.
 assert (Seam:Step n0 z -> lin3ya1_cond.kidStep n0 z).
 { intros H src Start En. destruct (H src Start En) as (dst & Run & Le). exists dst. split;[exact Run|exact (lin3ya0_free.seam_old (S n0) z dst Le)]. }
 assert (Dc:(leans k 0 \/ carries k 0) \/ (~leans k 0 /\ ~carries k 0)).
 { destruct (leans_dec k 0) as [L|L];[tauto|]. destruct (kind_dec (kindOf k 0) Carry) as [Cy|N];[left;right;exact (proj1 (kind_carry k 0) Cy)|right;split;[exact L|intro Cy;exact (N (proj2 (kind_carry k 0) Cy))]]. }
 destruct Dc as [Lw|(L & Cy)];[destruct (cover_low7 n0 z Kz Z2 K4 Lw) as [H|H];[left;exact (Seam H)|right;exact H]|].
 assert (Two:KIDTWO k -> KIDTWO7 k) by (intros [H|H];[contradiction|right;right;exact H]).
 assert (Rw:KIDROWS k -> KIDROWS7 k) by (intro H;exact (rows_67 k ltac:(clear -Kz Z2;unfold k;lia) (rows_new n0 z Kz Z1 K4 L H))). unfold KIDGAP7.
 destruct (kid_or_gap11 n0 z Kz Z1 K4) as [H|G];[left;exact H|]. fold k in G. unfold KIDGAP11 in G. destruct G as [G|[G|[G|G]]];try tauto.
 destruct (rear_cover11 n0 z Kz K4) as [St|G1];[|right;left;exact G1]. destruct (row_part n0 z Kz Z1 K4) as [Rp|G1];[|fold k in G1;tauto].
 left. apply Seam. apply (step_parts n0 z St Rp). apply (root_win7 n0 z Kz Z2 K4). fold k.
 pose proof (root11_root3 k ltac:(clear -Kz;unfold k;lia) G) as G3. unfold KIDROOT3,KIDROOT,KID_miss_thin in *. tauto.
Qed.
Theorem child_step7 k : 9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k \/ KIDGAP7 k.
Proof.
 intros K K4. assert (E:level (S (k-5))=k) by (unfold level;clear -K;lia).
 destruct (kid_or_gap7 (k-5) (k-7) ltac:(rewrite E;clear -K;lia) ltac:(clear -K;lia) ltac:(rewrite E;exact K4)) as [H|H];[left;exact (lin3ya1_cond.kid_stepAt k K K4 H)|right;rewrite E in H;exact H].
Qed.
(* INSIDE lin3yb5's list, and false at two real child levels *)
Theorem gap7_11 k : 7<=k -> KIDGAP7 k -> KIDGAP11 k.
Proof.
 intro K. unfold KIDGAP7,KIDROWS7,KID_row_low,KIDTWO7,KIDGAP11,KIDROWS,ROWGAP_date,KIDTWO,KID_lean,KID_two_carry.
 intros [G|[[G|[G|G]]|[G|[G|G]]]];try tauto.
 - right. left. left. destruct G as (j & J & (M & _)). exists j. exact (conj J M).
 - right. left. left. destruct G as (j & _ & J & L). exact (lean_miss k j K J L).
 - right. right. left. left. exact (proj1 (proj1 G)).
 - destruct G as ([G|G] & _);[right;right;left;left;exact (proj1 G)|right;left;left;exact (lean_miss k 0 K ltac:(lia) G)].
Qed.
Theorem gap7_false96 : ~KIDGAP7 96. Proof. intro G. exact (gap11_false96 (gap7_11 96 ltac:(lia) G)). Qed.
Theorem gap7_false288 : ~KIDGAP7 288. Proof. intro G. exact (gap11_false288 (gap7_11 288 ltac:(lia) G)). Qed.

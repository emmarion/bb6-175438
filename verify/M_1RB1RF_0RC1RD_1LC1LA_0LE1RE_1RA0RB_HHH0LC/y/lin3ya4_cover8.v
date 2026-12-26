(* lin3ya4_cover8, by hand (stage lin3ya4): THE CHILD COVER WITH NO STOP GAP, NO ROOT GAP; ROW TWO AND THE ROWS ONLY.
   rear_all   : EVERY child level has a rear stop (lin3ya4_rear0.RearStop): lin3yb5_cover.rear_cover11, and at lin3xw2_cover.rungLeft the exact exit of lin3xx5_kid.
   root_kinds8 : every root is lin3ya4_rt1.RootAny, or the root that walks row two once more (C = 3 mod 4, 15 A <= 352 X), or lowRoot8 (three kinds).
   low_rows8  : rows two and up are facts, no carry from row four on, the top dates; or KIDROWS8.
   head_eight : root and row two as one argument (lin3ya4_three3.HeadPart), row two ordinary or leaning; or lowRoot8.
   KIDGAP8 = KIDROWS8 \/ KID_carry_next \/ KID_low_root8.  Against lin3ya4_cover7.KIDGAP7: KID_merge_four is gone (stop), KID_two_near is gone (lin3xy1_near), KID_low_root7 loses the root at C = 3 mod 4,
     KID_three_even is cut to KID_three_carry (row three unpaid at a date 0 mod 4), and to the three kinds lowRoot8 of root when row three is unpaid at a date 2 mod 4.
   kid_or_gap8, child_step8 : NOTHING ASSUMED.   gap8_7 : KIDGAP8 implies KIDGAP7.   gap8_false96, gap8_false288.
   No level cap, no number test as a premise.  Not a statement that the machine never halts, and it does not say that a level in a gap fails. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3xx5_cover lin3xx5_kid lin3xy1_near lin3ya4_rear4 lin3xs4_kid lin3y03_num lin3ya8_z_xu6_kid lin3ya4_again1 lin3ya4_three3 lin3ya4_cover7 lin3xw9_top lin3e35_kap lin3e699_guard lin3ya0_width lin3ya0_free lin3ya1_cond lin3ya1_gaps lin3ex1_levels lin3x05_guard lin3e223_place lin3e671_law lin3e695_law lin3f18_sweep lin3i22_rear lin3v05_end lin3xu0_row lin3ya4_prod lin3ya4_rt2 lin3xw1_rows lin3e9_unit lin3e227_upper lin3ya8_z_xs4_kid.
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
Definition lowRoot8 (k:nat) : Prop := (rootFirst k /\ ~lin3f18_sweep.seedGap k) \/ (~rootFirst k /\ ((tollL (upperP k)<=contact k)%Z \/ (rootDate k mod 2=0 /\ (contact k<=AP (upperP k))%Z))).
(* unpaid at a date 2 mod 4 *)
Definition spent (k j:nat) : Prop := rU k j<>rM k j /\ (price k j<rowToll k j)%Z /\ rU k j mod 4=2.
Definition KID_low_root8 (k:nat) : Prop := (carriesL k 0 \/ leans k 0 \/ spent k 1) /\ lowRoot8 k.
Definition KID_three_carry (k:nat) : Prop := carries k 1.
Definition KIDROWS8 (k:nat) : Prop := GAP_missL k \/ KID_lean_up k \/ GAP_edge k \/ GAP_spent_high k \/ GAP_carry_high k \/ KID_three_carry k \/ KID_carry_up k \/ lin3ya4_cover7.KID_row_low k.
Definition KIDGAP8 (k:nat) : Prop := KIDROWS8 k \/ KID_carry_next k \/ KID_low_root8 k.
Lemma even_split k : KID_three_even k -> spent k 1 \/ carries k 1.
Proof.
 intros (Q & T & E). unfold spent,carries. assert (M:rU k 1 mod 4=2 \/ rU k 1 mod 4=0) by (pose proof (Nat.div_mod_eq (rU k 1) 4);pose proof (Nat.div_mod_eq (rU k 1) 2);pose proof (Nat.mod_upper_bound (rU k 1) 4 ltac:(lia));lia). tauto.
Qed.
Lemma even_join k : spent k 1 \/ carries k 1 -> KID_three_even k.
Proof.
 unfold spent,carries,KID_three_even. intros [(Q & T & M)|(Q & T & M)];(split;[exact Q|split;[exact T|]]);pose proof (Nat.div_mod_eq (rU k 1) 4);pose proof (Nat.div_mod_eq (rU k 1) 2);pose proof (Nat.mod_upper_bound (rU k 1) 2 ltac:(lia));lia.
Qed.
Section Kid.
Context {wdt:lin3ya0_width.Width}.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 2<=z.
Let Z1 : 1<=z := Nat.le_trans _ _ _ (Nat.le_succ_diag_r 1) Z2.
Hypothesis K4 : k mod 4=0.
(* THE STOP: no gap *)
Theorem rear_all : RearS n0.
Proof.
 destruct (rear_cover11 n0 z Kz K4) as [St|(_ & L)];[exact St|]. pose proof (lin3xx5_cover.left_drop k L) as B. pose proof (k7d n0 z Kz) as K. pose proof (lin3ya1_gaps.scale64 k K) as Pk.
 exists (21+4*lin3e699_guard.lastTurn k),(4*lin3e35_kap.PK k+9).
 apply (lin3ya4_rear4.rear_exitS n z Kz Pk (lin3xx5_kid.quadKid n) _ _ (lin3xs4_kid.sizes_of n lin3y03_num.Four K) (le_n _) (lin3ya8_z_xu6_kid.four_turns n z Kz) (lin3xx5_kid.any_exit_kid n z Kz K4 B)).
 intros rear c Site. exact (lin3xx5_kid.any_site n z rear c Kz K4 B Site).
Qed.
(* THE ROOT *)
Definition LateRoot : Prop := C mod 4=3 /\ (15*A k<=352*X k)%Z.
Theorem root_kinds8 : lin3ya4_cover7.AnyRoot n0 \/ LateRoot \/ lowRoot8 k.
Proof. destruct (lin3ya4_cover7.root_kinds n0 z Kz Z2 K4) as [R|R];[tauto|]. right. unfold LateRoot,lowRoot8. unfold lin3ya4_cover7.lowRoot in R. tauto. Qed.
(* THE ROWS *)
Lemma low_rows8 : (GoodE k 0 /\ (forall i,1<=i<1+(2+z) -> Good k i) /\ (forall i,2<=i<2+S z -> kindOf k i<>Carry) /\ topDates k) \/ KIDROWS8 k.
Proof.
 pose proof (k7d n0 z Kz) as K. pose proof (lin3xw9_top.top_dates k ltac:(clear -Kz Z2;lia)) as D. unfold KIDROWS8,lin3ya4_cover7.KID_row_low.
 destruct (all_lean n0 z Kz Z1 K4 (3+z) ltac:(clear -Kz;lia)) as [G|G];[|right;unfold ROWGAP_date in G;tauto]. destruct (kid_none_up n0 z Kz Z1 (S z) ltac:(clear -Kz;lia)) as [N|N];[|right;tauto].
 assert (U:(forall len,len<=2+z -> (forall i,1<=i<1+len -> ~leans k i) \/ KID_lean_up k)).
 { induction len as [|len IH];intro Ln;[left;intros i I;lia|]. destruct (IH ltac:(lia)) as [H|H];[|right;exact H].
   destruct (leans_dec k (1+len)) as [L|L];[right;exists (1+len);split;[lia|split;[lia|exact L]]|]. left. intros i I. destruct (Nat.eq_dec i (1+len)) as [->|Ne];[exact L|exact (H i ltac:(lia))]. }
 destruct (U (2+z) (le_n _)) as [H|H];[|right;tauto]. left. split;[exact (G 0 ltac:(lia))|]. split;[|split;[exact N|exact D]].
 intros i I. pose proof (G i ltac:(lia)) as Gi. pose proof (H i I) as Hi. clear -Gi Hi. unfold GoodE in Gi. tauto.
Qed.
Lemma far_two : rU k 0+5<=rM k 0.
Proof. exact (lin3xy1_near.two_far k ltac:(clear -Kz Z2;lia)). Qed.
Lemma lean_fact : GoodE k 0 -> leans k 0 -> LeanF k 0.
Proof. intros G0 L. pose proof (proj1 (proj2 (proj2 G0))) as F0. rewrite (kindE_lean k 0 L) in F0. exact F0. Qed.
(* ROOT AND ROW TWO, row two ordinary or leaning *)
Theorem head_eight : GoodE k 0 -> leans k 0 \/ (~leans k 0 /\ kindOf k 0<>Carry) -> lin3ya4_three3.HeadPart n0 \/ lowRoot8 k.
Proof.
 intros G0 Tw. pose proof far_two as Far. destruct root_kinds8 as [R|[(M & H)|T]];[| |right;exact T];left;destruct Tw as [L|(L & Nc)].
 - destruct R as (u & B & f & lo & Ra). exact (lin3ya4_three3.part_lean n0 z Kz Z1 K4 u B f lo Ra (lean_fact G0 L) Far).
 - destruct R as (u & B & f & lo & Ra). exact (lin3ya4_three3.part_any n0 z Kz Z1 K4 u B f lo Ra (proj1 (proj2 G0) L) Nc Far).
 - exact (lin3ya4_three3.part_lean_late n0 z Kz Z1 K4 M H (lean_fact G0 L) Far).
 - exact (lin3ya4_three3.part_late n0 z Kz Z1 K4 M H (proj1 (proj2 G0) L) Nc Far).
Qed.
Theorem step_eight : GoodE k 0 -> (forall i,1<=i<1+(2+z) -> Good k i) -> (forall i,2<=i<2+S z -> kindOf k i<>Carry) -> topDates k ->
 leans k 0 \/ (~leans k 0 /\ kindOf k 0<>Carry) -> Step n0 z \/ KID_three_carry k \/ lowRoot8 k.
Proof.
 intros G0 G N D Tw. destruct (kind_dec (kindOf k 1) Carry) as [E|E];[right;left;exact (proj1 (kind_carry k 1) E)|]. destruct (head_eight G0 Tw) as [H|H];[|tauto].
 left. refine (lin3ya4_three3.step_three n0 z Kz Z1 K4 rear_all H (conj _ D)).
 intros i I. split;[exact (G i I)|]. destruct (Nat.eq_dec i 1) as [->|Ne];[exact E|exact (N i ltac:(clear -I Ne;lia))].
Qed.
Theorem carry_eight : GoodE k 0 -> (forall i,1<=i<1+(2+z) -> Good k i) -> (forall i,2<=i<2+S z -> kindOf k i<>Carry) -> topDates k -> carriesL k 0 -> Step n0 z \/ KID_carry_next k \/ lowRoot8 k.
Proof.
 intros G0 G N D (Cy & L). destruct (kind_dec (kindOf k 1) Paid) as [Pd|Np];[|right;left;split;[exact (conj Cy L)|intro Q;exact (Np (proj2 (kind_paid k 1) Q))]].
 destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _). destruct rear_all as (hh & cb & St). pose proof far_two as Far. pose proof (proj1 (proj2 G0) L) as G2.
 assert (Pl:lin3xw1_rows.Plain k 1 (2+z)) by (intros i I;split;[exact (G i I)|];destruct (Nat.eq_dec i 1) as [->|Ne];[rewrite Pd;discriminate|exact (N i ltac:(clear -I Ne;lia))]).
 destruct root_kinds8 as [(u & B & f & lo & Ra)|[(M & H)|T]];[| |tauto];left;intros src Start Nx.
 - exact (lin3ya4_rt2.gen_carryB n0 z Kz Z1 u lo B f Ra hh cb src K4 Cq St G2 (proj2 (kind_carry k 0) Cy) Far Pl Pd D Start Nx).
 - exact (lin3ya4_again1.gen_carry_again n0 z Kz Z1 M H hh cb src K4 St G2 (proj2 (kind_carry k 0) Cy) Far Pl Pd D Start Nx).
Qed.
(* ROW TWO ORDINARY AND ROW THREE NOT UNPAID AT AN EVEN DATE: every root, by the older root parts *)
Theorem plain_eight : ~leans k 0 -> ~carries k 0 -> ~KID_three_even k -> Step n0 z \/ KIDROWS8 k.
Proof.
 intros L Cy N3. pose proof (k7d n0 z Kz) as K. pose proof (lin3ya1_gaps.scale64 k K) as Pk. pose proof far_two as Far.
 assert (Rw:KIDROWS k -> KIDROWS8 k) by (intro H;pose proof (lin3ya4_cover7.rows_new7 n0 z Kz Z2 (rows_new n0 z Kz Z1 K4 L H)) as Q;unfold lin3ya4_cover7.KIDROWS7 in Q;unfold KIDROWS8;tauto).
 assert (Tw:~KIDTWO k) by (intros [H|H];[exact (Cy H)|unfold KID_two_near in H;clear -H Far;lia]).
 assert (St:exists hh cb,lin3ya8_z_xu1_kid.StopM n hh cb) by exact (lin3xx5_cover.kid_cover11 n z Kz K4 Pk).
 assert (Go:(forall hh cb src,lin3ya8_z_xu1_kid.StopM n hh cb -> c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src -> lin3ya8_z_xs4_kid.lineStep n z src) -> Step n0 z).
 { intros H src Start Nx. destruct St as (hh & cb & S0). exact (H hh cb src S0 Start Nx). }
 destruct (kid_parts_cover n0 z Kz Z1) as [Pt|[G|[G|[G|G]]]];[left;exact (Go (kid_after_stop n0 z Kz Z1 K4 Pt))|right;exact (Rw G)|destruct (Tw G)| |].
 - destruct (row_part n0 z Kz Z1 K4) as [Rp|[R|R]];[|right;exact (Rw R)|destruct (Tw R)]. left. exact (step_parts n0 z rear_all Rp (lin3ya4_cover7.root_win7 n0 z Kz Z2 K4 G)).
 - destruct (pair_step n0 z Kz Z1 K4 G) as [H|[H|H]];[right;exact (Rw H)|destruct (Tw H)|left;exact (Go H)].
Qed.
Theorem cover_eight : Step n0 z \/ KIDGAP8 k.
Proof.
 unfold KIDGAP8,KID_low_root8. destruct low_rows8 as [(G0 & G & N & D)|R];[|tauto].
 destruct (leans_dec k 0) as [L|L]; [destruct (step_eight G0 G N D (or_introl L)) as [H|[H|H]];[tauto|right;left;unfold KIDROWS8;tauto|tauto]|].
 destruct (kind_dec (kindOf k 0) Carry) as [E|E]; [assert (Cy:carriesL k 0) by exact (conj (proj1 (kind_carry k 0) E) L);destruct (carry_eight G0 G N D Cy) as [H|[H|H]];tauto|].
 assert (Cy:~carries k 0) by (intro Q;exact (E (proj2 (kind_carry k 0) Q))).
 assert (Dc:KID_three_even k \/ ~KID_three_even k).
 { unfold KID_three_even. destruct (Nat.eq_dec (rU k 1) (rM k 1)) as [Q|Q];[tauto|]. destruct (Z_lt_ge_dec (price k 1) (rowToll k 1)) as [T|T];[|right;intros (_ & T' & _);exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ T' (Z.ge_le _ _ T)))].
   destruct (Nat.eq_dec (rU k 1 mod 2) 0) as [M|M];tauto. }
 destruct Dc as [Ev|Ne];[|destruct (plain_eight L Cy Ne);tauto].
 destruct (even_split k Ev) as [Sp|Ca];[|right;left;unfold KIDROWS8;tauto].
 destruct (step_eight G0 G N D (or_intror (conj L E))) as [H|[H|H]];[tauto|right;left;unfold KIDROWS8;tauto|tauto].
Qed.
End Kid.
(* AT THE CHAIN'S WIDTH *)
Local Existing Instance lin3ya0_width.w1024.
Theorem kid_or_gap8 n0 z : level (S n0)=z+7 -> 2<=z -> level (S n0) mod 4=0 -> lin3ya1_cond.kidStep n0 z \/ KIDGAP8 (level (S n0)).
Proof.
 intros Kz Z2 K4. destruct (cover_eight n0 z Kz Z2 K4) as [H|H];[left|right;exact H].
 intros src Start En. destruct (H src Start En) as (dst & Run & Le). exists dst. split;[exact Run|exact (lin3ya0_free.seam_old (S n0) z dst Le)].
Qed.
Theorem child_step8 k : 9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k \/ KIDGAP8 k.
Proof.
 intros K K4. assert (E:level (S (k-5))=k) by (unfold level;clear -K;lia).
 destruct (kid_or_gap8 (k-5) (k-7) ltac:(rewrite E;clear -K;lia) ltac:(clear -K;lia) ltac:(rewrite E;exact K4)) as [H|H];[left;exact (lin3ya1_cond.kid_stepAt k K K4 H)|right;rewrite E in H;exact H].
Qed.
(* INSIDE THE OLDER LIST, and false at two real child levels *)
Theorem gap8_7 k : KIDGAP8 k -> lin3ya4_cover7.KIDGAP7 k.
Proof.
 pose proof (even_join k) as J. unfold KIDGAP8,KIDROWS8,KID_three_carry,KID_low_root8,lowRoot8,lin3ya4_cover7.KIDGAP7,lin3ya4_cover7.KIDROWS7,lin3ya4_cover7.KIDTWO7,lin3ya4_cover7.KID_low_root7,lin3ya4_cover7.lowRoot. tauto.
Qed.
Theorem gap8_false96 : ~KIDGAP8 96. Proof. intro G. exact (lin3ya4_cover7.gap7_false96 (gap8_7 96 G)). Qed.
Theorem gap8_false288 : ~KIDGAP8 288. Proof. intro G. exact (lin3ya4_cover7.gap7_false288 (gap8_7 288 G)). Qed.

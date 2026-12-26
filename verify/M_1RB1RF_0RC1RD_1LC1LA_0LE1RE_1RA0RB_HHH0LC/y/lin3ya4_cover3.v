(* lin3ya4_cover3, by hand (stage lin3ya4): THE CHILD COVER WITH THE MISSING ROOT ENTERED (after lin3ya4_cover2.kid_or_gap2), AND ITS GAPS CHECKED TO BE FALSE AT REAL LEVELS.
   kid_miss     : no marker at the root and the root's price between AP and the toll (KID_miss, both parities): the child step, or a gap of the stop, of the rows, of row two, or the thin rest missThin.
   KID_miss_thin: KID_miss together with lin3ya4_miss2.missThin; in the level's own numbers only (root date, contact, upperP), no free variable.
   kid_or_gap3  : NOTHING ASSUMED: the machine's step kidStep, or KIDGAP3.  gap3_sub : KIDGAP3 implies KIDGAP2.
   false96, false288 : every gap of KIDGAP2, so of KIDGAP3, is FALSE at the child levels 96 and 288 (theorems: the two tables lin3y04_l96.table and lin3xs2_l288.table pass the common checker, then lin3ya4_clear.clear_four).
   step96_cover, step288_cover : so the cover itself gives the two steps, from their entries only.
   No level cap in the cover.  Not a statement that the machine never halts, and it does not say that a level in a gap fails. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3ya0_width lin3ya0_free lin3ya1_cond lin3ya1_gaps lin3xw1_two lin3xv9_cover lin3xu0_row lin3ex1_levels lin3e671_law lin3i22_rear lin3v05_end lin3ya8_z_xs4_kid lin3xs6_z_f10_guard lin3ya4_prod lin3ya4_rear4 lin3ya4_miss0 lin3ya4_miss2 lin3ya4_cover2 lin3ya4_clear lin3ya2_fast0 lin3y03_level lin3y03_num lin3y04_level lin3y04_l96 lin3xs2_l288.
From Coq Require Import List Arith Lia ZArith.
From L3 Require Import lin3e221_loop lin3xu0_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3xw1_cover lin3ya4_cover2.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e671_law.rootDate.
Definition KID_miss_thin (k:nat) : Prop := KID_miss k /\ lin3ya4_miss2.missThin k.
Definition KIDROOT3 (k:nat) : Prop := KID_mid_one k \/ KID_occ_one k \/ KID_occ_three k \/ KID_miss_thin k.
Definition KIDGAP3 (k:nat) : Prop := KIDSTOP2 k \/ KIDROWS k \/ KIDTWO k \/ KIDROOT3 k.
Theorem gap3_sub k : KIDGAP3 k -> KIDGAP2 k.
Proof. unfold KIDGAP3,KIDGAP2,KIDROOT3,KIDROOT2,KID_miss_thin. tauto. Qed.
Section Kid.
Context {wdt:lin3ya0_width.Width}.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Theorem kid_miss : k mod 4=0 -> KID_miss k ->
 (forall src,c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src -> lin3ya8_z_xs4_kid.lineStep n z src) \/ lin3ya4_rear4.REARGAP k \/ KIDROWS k \/ KIDTWO k \/ KID_miss_thin k.
Proof.
 intros K4 Mi. pose proof (k7d n0 z Kz) as K. pose proof (lin3ya1_gaps.scale64 k K) as Pk. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _ & Cq & _). unfold KIDTWO.
 assert (Ms:lin3ya4_miss0.missing k) by (destruct Mi as (_ & H);exact H).
 destruct (lin3xv9_cover.half_room n0 z Kz) as (Hr & Big).
 destruct (lin3ya4_miss2.miss_cover 0 19 n0 ltac:(lia) K Hr ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Ms) as [(B & f & gr & Ro & Gr & Rd)|Th];[|right;right;right;right;exact (conj Mi Th)].
 destruct (lin3ya4_rear4.rear_cover n z Kz K4 Pk) as [(hh & cb & St)|G];[|right;left;exact G].
 destruct (kid_rows_cover n0 z Kz Z1) as [(G & Rw)|R];[|right;right;left;exact R].
 destruct (kind_dec (kindOf k 0) Carry) as [Cy|Nc];[right;right;right;left;left;exact (proj1 (kind_carry _ _) Cy)|].
 destruct (Nat.lt_ge_cases (rM k 0) (rU k 0+5)) as [Nr|Far];[right;right;right;left;right;exact Nr|].
 destruct (lin3xw1_two.two_kid n z Kz G Nc Far) as (mg & fr3 & Mg & Two). left. intros src Start Nx.
 exact (lin3ya4_miss0.gen_left n0 z hh cb B f _ mg fr3 src Kz K4 Z1 Pk C12 Cq Ms Ro (lin3ya4_miss2.law_of k B f gr K Gr Rd) ltac:(clear -Big;lia) St Two (Rw _ _ mg fr3 Mg (lin3xw1_two.two_ok k K G Nc Far)) Start Nx).
Qed.
End Kid.
(* AT THE CHAIN'S WIDTH *)
Local Existing Instance lin3ya0_width.w1024.
Theorem kid_or_gap3 n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=0 -> lin3ya1_cond.kidStep n0 z \/ KIDGAP3 (level (S n0)).
Proof.
 intros Kz Z1 K4. destruct (kid_or_gap2 n0 z Kz Z1 K4) as [S|G];[left;exact S|]. set (k:=level (S n0)) in *. unfold KIDGAP3,KIDROOT3.
 unfold KIDGAP2,KIDROOT2 in G. destruct G as [G|[G|[G|[G|[G|[G|G]]]]]];try tauto.
 destruct (kid_miss n0 z Kz Z1 K4 G) as [H|[H|[H|[H|H]]]];try (fold k in H;tauto).
 - left. intros src Start En. destruct (H src Start En) as (dst & Run & Le). exists dst. split;[exact Run|exact (lin3ya0_free.seam_old (S n0) z dst Le)].
 - right. left. unfold lin3ya4_rear4.REARGAP in H. fold k in H. unfold KIDSTOP2. tauto.
Qed.
Theorem child_step3 k : 9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k \/ KIDGAP3 k.
Proof.
 intros K K4. assert (E:level (S (k-5))=k) by (unfold level;clear -K;lia).
 destruct (kid_or_gap3 (k-5) (k-7) ltac:(rewrite E;clear -K;lia) ltac:(clear -K;lia) ltac:(rewrite E;exact K4)) as [H|H];[left;exact (lin3ya1_cond.kid_stepAt k K K4 H)|right;rewrite E in H;exact H].
Qed.
(* THE GAPS ARE FALSE AT TWO REAL CHILD LEVELS.  96: the table of lin3y04_l96 with the labels of the common checker lin3y03_level *)
Definition table96 : lin3y03_level.RegLevel := lin3y03_level.Build_RegLevel lin3y03_num.Four lin3y03_num.First lin3y03_level.Paid
 (lin3y03_level.gQ lin3y04_l96.table) (lin3y03_level.gC lin3y04_l96.table) (lin3y03_level.gCut lin3y04_l96.table).
Lemma common96 : lin3y03_level.commonT 91 89 table96=true.
Proof. apply lin3ya2_fast0.y03_level_commonT_by. vm_cast_no_check (eq_refl true). Qed.
Lemma ends96 : lin3ya4_clear.endsT 89 table96=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma even96 : (lin3y03_level.gC table96 mod 2=0)%Z. Proof. vm_cast_no_check (eq_refl 0%Z). Qed.
Lemma common288 : lin3y03_level.commonT 283 281 lin3xs2_l288.table=true.
Proof. apply lin3ya2_fast0.y03_level_commonT_by. vm_cast_no_check (eq_refl true). Qed.
Lemma ends288 : lin3ya4_clear.endsT 281 lin3xs2_l288.table=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma even288 : (lin3y03_level.gC lin3xs2_l288.table mod 2=0)%Z. Proof. vm_cast_no_check (eq_refl 0%Z). Qed.
Theorem false96 : ~KIDGAP2 96. Proof. exact (lin3ya4_clear.clear_four 91 89 table96 common96 (or_introl eq_refl) ends96 eq_refl eq_refl even96). Qed.
Theorem false288 : ~KIDGAP2 288. Proof. exact (lin3ya4_clear.clear_four 283 281 lin3xs2_l288.table common288 (or_intror eq_refl) ends288 eq_refl eq_refl even288). Qed.
Theorem step96_cover : lin3ex1_levels.stepAt 96.
Proof. destruct (child_step3 96 ltac:(lia) eq_refl) as [S|G];[exact S|exfalso;exact (false96 (gap3_sub _ G))]. Qed.
Theorem step288_cover : lin3ex1_levels.stepAt 288.
Proof. destruct (child_step3 288 ltac:(lia) eq_refl) as [S|G];[exact S|exfalso;exact (false288 (gap3_sub _ G))]. Qed.

(* lin3ya4_cover2, by hand (stage lin3ya4): THE CHILD COVER WITH THE SMALLER LIST OF GAPS (after lin3xw1_cover.kid_or_gap).
   two_late_kinds : row two of any good kind but Carry, read one call later (lin3ya4_ltwo: paid, tall, odd, Spent), under an occupied root at C = 3 mod 4.
   kid_pair       : the occupied root at C = 3 mod 4 with A <= 16 X, over ANY row two (KID_K3 and KID_K3_tall): the arguments of the child product, or a gap of the rows or of row two.
   kid_short      : the root behind the shorter child (KID_short_one) with the stop cover lin3ya4_rear4.rear_cover: the child step, or a gap of the stop, the rows or row two.
   kid_or_gap2    : NOTHING ASSUMED: the machine's step kidStep, or KIDGAP2.  Gone from lin3xw1's list: KID_short_one, KID_K3, KID_K3_tall; the fourth-merge gap is lin3ya5's smaller one.
   gap2_sub       : KIDGAP2 implies the old list.
   No level cap, no boolean test as a premise.  Not a statement that the machine never halts, and it does not say that a level in a gap fails. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3ya0_width lin3ya0_free lin3ya1_cond lin3ya1_cover lin3ya1_parts lin3ya1_gaps lin3ya5_cover lin3xv1_kid lin3xv1_kidm lin3xv1_cover lin3xw1_cover lin3xw1_two lin3xw1_rows lin3xv6_cover lin3xv6_kind lin3xv6_link lin3xv2_cover lin3xv2_kid lin3xt7_root lin3xu0_row lin3xu0_state lin3ex1_levels lin3x05_guard lin3e223_place lin3e671_law lin3e83_law lin3i22_rear lin3v05_end lin3exk_law lin3e786_test lin3y03_num lin3ya8_z_xu1_kid lin3ya8_z_xs4_kid lin3ya4_prop lin3ya4_prod lin3ya4_prod2 lin3ya4_genp lin3ya4_late lin3ya4_ltwo lin3ya4_rear0 lin3ya4_rear4 lin3ya4_rear5.
From Coq Require Import List Arith Lia ZArith.
From L3 Require Import lin3e221_loop lin3xu0_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3xw1_cover.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Notation upperP := lin3e223_place.upperP.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Local Notation A k := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
Local Notation StopM := lin3ya8_z_xu1_kid.StopM.
Local Opaque lin3e671_law.rootDate.
(* THE SMALLER LIST.  Every name is an old one. *)
Definition KIDROOT2 (k:nat) : Prop := KID_mid_one k \/ KID_occ_one k \/ KID_occ_three k \/ KID_miss k.
Definition KIDSTOP2 (k:nat) : Prop := lin3xv1_kid.KID_two k \/ lin3xv1_cover.GAP_four k \/ (lin3xv1_kid.KID_merge_four k /\ lin3ya5_cover.quadLeft k) \/ lin3xv1_kidm.KID_toll k.
Definition KIDGAP2 (k:nat) : Prop := KIDSTOP2 k \/ KIDROWS k \/ KIDTWO k \/ KIDROOT2 k.
Theorem gap2_sub k : KIDGAP2 k -> lin3ya1_cover.kidGap k \/ KIDGAP k.
Proof. unfold KIDGAP2,KIDSTOP2,KIDROOT2,lin3ya1_cover.kidGap,KIDGAP,KIDROOT. tauto. Qed.
Section Kid.
Context {wdt:lin3ya0_width.Width}.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Theorem two_late_kinds : Good k 0 -> kindOf k 0<>Carry -> rU k 0+5<=rM k 0 -> 16<=C -> C mod 4=3 -> (contact k<=4*X k)%Z -> exists mg fr3,(22<=mg<=23)%Z /\ lin3ya4_late.TwoLate n mg fr3.
Proof.
 intros G Nc Far C16 M X4. pose proof (k7d n0 z Kz) as K.
 assert (Rg:forall v,(22<=21+lin3f27_link.botMg v<=23)%Z) by (intro v;pose proof (lin3f27_fold.botMg_bound v);lia).
 destruct (kindOf k 0) eqn:E.
 - destruct (lin3xw1_two.two_paid k K G Far E) as (St & _ & E5 & Ep & _ & Bg). do 2 eexists. split;[|exact (lin3ya4_ltwo.tight_late n z Kz C16 M X4 St E5 Ep Bg)]. exact (Rg _).
 - exfalso. unfold kindOf in E. destruct (_ =? _);[discriminate|]. destruct (_ <=? _)%Z;[discriminate|]. destruct (Nat.odd _);[discriminate|]. destruct (_ =? 2);discriminate.
 - exfalso. destruct G as (_ & F & _). rewrite E in F. change (rU k 0=rM k 0) in F. lia.
 - do 2 eexists. split;[|exact (lin3ya4_ltwo.odd_late n z Kz C16 M X4 (lin3xw1_two.two_odd_of k K G Far E))]. exact (Rg _).
 - do 2 eexists. split;[|exact (lin3ya4_ltwo.low_late n z Kz C16 M X4 (lin3xw1_two.two_low_of k K G Far E))]. exact (Rg _).
 - exfalso. exact (Nc eq_refl).
Qed.
Theorem kid_pair fi : C mod 4=3 -> (A k<=16*X k)%Z ->
 (exists mg fr3,lin3ya4_prop.HeadK n fi lin3ya4_prop.none lin3ya4_prop.none mg fr3 /\ lin3ya4_genp.KidRowsG n0 z lin3ya4_prop.none lin3ya4_prop.none mg fr3) \/ KIDROWS k \/ KIDTWO k.
Proof.
 intros M A16. pose proof (k7d n0 z Kz) as K. unfold KIDTWO. destruct (kid_rows_cover n0 z Kz Z1) as [(G & Rw)|R];[|right;left;exact R].
 destruct (kind_dec (kindOf k 0) Carry) as [Cy|Nc];[right;right;left;exact (proj1 (kind_carry _ _) Cy)|].
 destruct (Nat.lt_ge_cases (rM k 0) (rU k 0+5)) as [Nr|Far];[right;right;right;exact Nr|].
 destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & C20 & _ & _). pose proof (lin3ya4_prod.odd_of _ _ M (or_intror eq_refl)) as Od.
 assert (R3:exists r,(r=lin3y03_num.Low \/ r=lin3y03_num.Mid \/ r=lin3y03_num.High) /\ lin3y03_num.rootP k r).
 { destruct (lin3xt7_root.occ_tri k Od A16) as [L|[Mi|H]];[exists lin3y03_num.Low|exists lin3y03_num.Mid|exists lin3y03_num.High];(split;[tauto|assumption]). }
 destruct R3 as (r & R3 & RP). pose proof (lin3ya4_prod2.root_four k r K M R3 RP) as X4.
 destruct (two_late_kinds G Nc Far ltac:(clear -C20;lia) M X4) as (mg & fr3 & Mg & Two). left. exists mg,fr3.
 split;[exact (lin3ya4_prod2.head_kinds n z fi mg fr3 Kz (lin3ya1_gaps.scale64 k K) M X4 Two)|exact (Rw _ _ mg fr3 Mg (lin3xw1_two.two_ok k K G Nc Far))].
Qed.
Theorem pair_step : k mod 4=0 -> KIDPAIR k -> KIDROWS k \/ KIDTWO k \/
 (forall hh cb src,StopM n hh cb -> c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src -> lin3ya8_z_xs4_kid.lineStep n z src).
Proof.
 intros K4 Pr. assert (H:C mod 4=3 /\ (A k<=16*X k)%Z) by (destruct Pr as [(M & (H & _) & _)|(M & (H & _) & _)];exact (conj M H)). destruct H as (M & A16).
 destruct (kid_pair false M A16) as [(mg & fr3 & Hd & Rw)|H];[|tauto]. right. right. intros hh cb src St Start Nx.
 exact (lin3ya4_genp.gen_level n0 z false hh cb _ _ mg fr3 src Kz K4 Z1 (lin3ya4_prop.stop_all n false hh cb St) Hd Rw Start Nx).
Qed.
Theorem kid_short : k mod 4=0 -> KID_short_one k ->
 (forall src,c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src -> lin3ya8_z_xs4_kid.lineStep n z src) \/ lin3ya4_rear4.REARGAP k \/ KIDROWS k \/ KIDTWO k.
Proof.
 intros K4 (M & Sh). pose proof (k7d n0 z Kz) as K. pose proof (lin3ya1_gaps.scale64 k K) as Pk. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _ & Cq & _). unfold KIDTWO.
 destruct (lin3ya4_rear4.rear_cover n z Kz K4 Pk) as [(hh & cb & St)|G];[|right;left;exact G].
 destruct (kid_rows_cover n0 z Kz Z1) as [(G & Rw)|R];[|right;right;left;exact R].
 destruct (kind_dec (kindOf k 0) Carry) as [Cy|Nc];[right;right;right;left;exact (proj1 (kind_carry _ _) Cy)|].
 destruct (Nat.lt_ge_cases (rM k 0) (rU k 0+5)) as [Nr|Far];[right;right;right;right;exact Nr|].
 destruct (lin3xw1_two.two_kid n z Kz G Nc Far) as (mg & fr3 & Mg & Two). left. intros src Start Nx.
 exact (lin3ya4_rear5.gen_short_rear n0 z hh cb mg fr3 src Kz K4 Z1 Pk C12 Cq M Sh St Two (Rw _ _ mg fr3 Mg (lin3xw1_two.two_ok k K G Nc Far)) Start Nx).
Qed.
End Kid.
(* AT THE CHAIN'S WIDTH *)
Local Existing Instance lin3ya0_width.w1024.
Theorem kid_or_gap2 n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=0 -> lin3ya1_cond.kidStep n0 z \/ KIDGAP2 (level (S n0)).
Proof.
 intros Kz Z1 K4. set (k:=level (S n0)) in *. unfold KIDGAP2,KIDSTOP2,KIDROOT2.
 assert (Seam:(forall src,c0 -[tm]->+ src -> lin3ya0_free.entryF n0 z src -> lin3ya8_z_xs4_kid.lineStep (S n0) z src) -> lin3ya1_cond.kidStep n0 z).
 { intros H src Start En. destruct (H src Start En) as (dst & Run & Le). exists dst. split;[exact Run|exact (lin3ya0_free.seam_old (S n0) z dst Le)]. }
 assert (St:(exists hh cb,StopM (S n0) hh cb) \/ KIDSTOP2 k).
 { unfold KIDSTOP2. exact (lin3ya5_cover.kid_cover_quad (S n0) z Kz K4 (lin3ya1_gaps.scale64 k (k7d n0 z Kz))). }
 unfold KIDSTOP2 in St. destruct (kid_parts_cover n0 z Kz Z1) as [Pt|G].
 - destruct St as [(hh & cb & St)|G];[left|tauto]. apply Seam. intros src Start En. exact (kid_after_stop n0 z Kz Z1 K4 Pt hh cb src St Start En).
 - fold k in G. unfold KIDGAP,KIDROOT in G. destruct G as [G|[G|[[G|[G|[G|[G|G]]]]|G]]];[tauto|tauto|tauto|tauto| |tauto|tauto|].
   + destruct (kid_short n0 z Kz Z1 K4 G) as [H|[H|[H|H]]];[left;exact (Seam H)|unfold lin3ya4_rear4.REARGAP in H;fold k in H;tauto|tauto|tauto].
   + destruct (pair_step n0 z Kz Z1 K4 G) as [H|[H|H]];[tauto|tauto|]. destruct St as [(hh & cb & St)|St];[left|tauto].
     apply Seam. intros src Start En. exact (H hh cb src St Start En).
Qed.
(* the same in the level k *)
Theorem child_step2 k : 9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k \/ KIDGAP2 k.
Proof.
 intros K K4. assert (E:level (S (k-5))=k) by (unfold level;clear -K;lia).
 destruct (kid_or_gap2 (k-5) (k-7) ltac:(rewrite E;clear -K;lia) ltac:(clear -K;lia) ltac:(rewrite E;exact K4)) as [H|H];[left;exact (lin3ya1_cond.kid_stepAt k K K4 H)|right;rewrite E in H;exact H].
Qed.

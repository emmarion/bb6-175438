(* lin3xx8_cover (stage lin3xx8, by hand): THE CHILD WITHOUT KID_toll.
   full_stop10    : 75/11 < R <= 160 gives StopM.  Nothing is left open: a First root without the seed gap asks AP P < V only (lin3xx8_kfirst), and marker 0 gone says just that.
   kid_cover10    : StopM, or the MergeFour strips of the ladder (KID_merge_four and rungLeft).  No other stop gap.
   toll_step      : KID_toll k gives the machine's step, or a row gap, or a row-two gap: the root is First, so none of the root gaps holds.
   child_step10   : stepAt k, or KIDGAP10 = lin3ya4_cover5.KIDGAP5 without KID_toll.   child_final10 : the same for lin3ya1_final.childGapF.
   StopM says nothing without the root it is read at; toll_step and child_step10 end in the machine's step.
   No level cap, no number test as a premise.  Not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3ya0_width lin3ya1_cond lin3ya1_gaps lin3ya1_parts lin3ya1_final lin3ya1_real lin3ex1_levels lin3xw1_cover lin3xw2_cover lin3ya4_cover2 lin3ya4_cover3 lin3ya4_cover4 lin3ya4_cover5 lin3ya5_cover lin3yb3_cover lin3xx8_kfirst.
From L3 Require lin3xv1_date lin3xv1_cover lin3xv1_kid lin3xv1_kidm lin3ya8_z_xv1_kidm lin3ya8_z_xu1_kid lin3ya8_z_xs4_kid lin3ya8_z_xs9_kid lin3ya8_z_xs9_lift lin3ya8_z_xs8_kstop lin3xs8_kstop lin3xs8_band lin3xs4_kid lin3w48_c_w41_level lin3w37_stop lin3ex4_ostop.
From L3 Require lin3x05_shape lin3x05_guard lin3x05_child lin3x11_guard lin3e669_origin lin3h95_root lin3e305_room lin3xv7_root lin3w27_under lin3e573_order lin3e259_index lin3e504_hist lin3e695_law lin3e696_law lin3f18_sweep lin3e671_law lin3e699_guard lin3e699_pin lin3e83_law lin3e9_unit lin3i08_join lin3e41_tow lin3xv2_cover lin3exk_law.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Local Notation StopM := lin3ya8_z_xu1_kid.StopM.
Local Notation markS := lin3xv1_cover.markS.
Local Notation KID_toll := lin3xv1_kidm.KID_toll.
Local Notation KID_two := lin3xv1_kid.KID_two.
Local Notation KID_merge_four := lin3xv1_kid.KID_merge_four.
Local Notation GAP_four := lin3xv1_cover.GAP_four.
Local Notation quadLeft := lin3ya5_cover.quadLeft.
Local Notation rungLeft := lin3xw2_cover.rungLeft.
Local Opaque lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e699_pin.measured lin3e83_law.pK lin3e35_kap.PK lin3e223_place.upperP.
(* A First root's contact is over the ceiling AP (at an odd date the contact sits one marker above the price) *)
Lemma first_contact k : 7<=k -> rootDate k mod 2=1 -> lin3e695_law.rootFirst k (rootDate k) -> (AP (upperP k)<contact k)%Z.
Proof.
 intros K Odd Fi. destruct (Z_lt_le_dec (AP (upperP k)) (contact k)) as [H|H];[exact H|exfalso].
 refine (lin3w27_under.not_first k (rootDate k) K _ Fi). destruct (lin3xv7_root.root_nums k K Odd) as (_ & _ & _ & _ & Nn).
 destruct (lin3e669_origin.bottom_ready k K) as [(D & _) _]. unfold lin3x05_guard.contact in *. cbv zeta in *.
 pose proof (Nat.div_mod_eq (rootDate k) 2) as E. rewrite Odd in E.
 assert (M:lin3e259_index.markerAt 2 (rootDate k)=S (rootDate k/2)).
 { unfold lin3e259_index.markerAt. symmetry. apply (Nat.div_unique _ 2 _ 0);clear -E;lia. }
 rewrite M in *. pose proof (lin3x11_guard.third_marker (lowD k 3) (lin3e504_hist.due k 0) (rootDate k) (rootDate k/2) D
  ltac:(rewrite (lin3h95_root.root_kap k 3);exact (lin3e305_room.kap_all k 0 ltac:(clear - K;lia))) ltac:(rewrite (lin3h95_root.root_lam k 3);vm_compute;discriminate) ltac:(clear -E;lia) Nn) as T.
 destruct (Z_lt_le_dec (lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) (rootDate k) (rootDate k/2)) 0) as [Ng|Ng].
 - pose proof (Z.le_trans _ _ _ Nn H) as A0. clear -Ng A0. lia.
 - clear -T H Ng. lia.
Qed.
(* so a First root is in none of the root gaps *)
Lemma first_no_root k : 7<=k -> lin3e695_law.rootFirst k (rootDate k) -> ~lin3xw1_cover.KIDROOT k /\ ~lin3xw1_cover.KIDPAIR k.
Proof.
 intros K Fi. assert (O:rootDate k mod 4=1 \/ rootDate k mod 4=3 -> (contact k<=AP (upperP k))%Z -> False).
 { intros M H. pose proof (first_contact k K ltac:(destruct M as [M|M];[exact (lin3xv7_cover.odd_one _ M)|exact (lin3xv7_cover.odd_three _ M)]) Fi) as A. clear -A H. lia. }
 split.
 - unfold lin3xw1_cover.KIDROOT. intros [(M & H)|[(M & (_ & H) & _)|[(M & (_ & H))|[(M & _ & H)|(NF & _)]]]].
   + apply (O (or_introl M)). refine (lin3ya4_cover4.cap_low k K (lin3xv7_cover.odd_one _ M) _). destruct H as (_ & H). clear -H K.
     pose proof (lin3w22_mid.upper_big k K) as Big. change (2^20)%Z with 1048576%Z in Big. pose proof (Nat2Z.is_nonneg (upperP k)). lia.
   + exact (O (or_introl M) H).
   + exact (O (or_introl M) (lin3ya4_cover4.cap_low k K (lin3xv7_cover.odd_one _ M) H)).
   + exact (O (or_intror M) H).
   + exact (NF Fi).
 - unfold lin3xw1_cover.KIDPAIR. intros [(M & (_ & H) & _)|(M & (_ & H) & _)];exact (O (or_intror M) H).
Qed.
Section Kid.
Context {wdt:lin3ya0_width.Width}.
Variables n z:nat.
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Hypotheses (Ek:k=z+7) (K4:k mod 4=0) (Pk:(64<=pK k)%Z).
(* marker 0 gone: all three root kinds, no toll test *)
Theorem gone_stop10 : lin3xs8_band.fullFour k q -> markS k=0 -> StopM n (18+4*q) (PK k+4).
Proof.
 intros W M. assert (K:7<=k) by (clear -Ek;lia). pose proof (lin3xv1_date.root_before_stop k K) as Cq. pose proof (lin3x05_shape.root_big n z Ek) as Big.
 destruct (lin3w48_c_w41_level.lift_sides n z Ek) as (Rm & U4). pose proof (lin3xs4_kid.sizes_of n lin3y03_num.Lift K) as Sz.
 destruct (lin3xv1_cover.mark_split k ltac:(clear - Cq;lia)) as [J|J];[rewrite M in J;destruct (Nat.lt_irrefl 0 J)|].
 split;[|split].
 - intros RC Sg. split;[exact Sz|]. exists (lin3w37_stop.wideTail n). split;[exact (lin3xs8_kstop.full_kid_site n z Ek K4 W Rm Cq)|exact (lin3ya8_z_xs8_kstop.full_kid_stop n z Ek K4 Pk W J Rm U4 Cq Big RC Sg)].
 - intros Od Ca Og. split;[exact Sz|]. exists (lin3ex4_ostop.occTail n). split;[exact (lin3xs8_kstop.full_occ_site n z Ek K4 W Rm Cq)|exact (lin3ya8_z_xs8_kstop.full_occ_stop n z Ek K4 Pk W J Rm U4 Cq Big Od Ca Og)].
 - intro Fi. split;[exact Sz|]. exists (lin3w37_stop.wideTail n). split;[exact (lin3xs8_kstop.full_kid_site n z Ek K4 W Rm Cq)|exact (lin3xx8_kfirst.full_stop_any n z Ek K4 Pk W J Rm U4 Cq Big Fi)].
Qed.
Theorem toll_stop : KID_toll k -> StopM n (18+4*q) (PK k+4).
Proof. intros (W & M & _). exact (gone_stop10 W M). Qed.
Theorem full_stop10 : lin3xs8_band.fullFour k q -> StopM n (18+4*q) (PK k+4).
Proof. intro W. destruct (lin3ya8_z_xv1_kidm.full_m n z Ek K4 Pk W) as [S|G];[exact S|exact (toll_stop G)]. Qed.
End Kid.
Section Width.
Context {wdt:lin3ya0_width.Width}.
Theorem kid_cover10 n z : let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> (exists hh cb,StopM n hh cb) \/ (KID_merge_four k /\ rungLeft k).
Proof.
 intros k Kz K4 P64. destruct (lin3yb3_cover.kid_cover9 n z Kz K4 P64) as [S|[(M & Q)|G]];[left;exact S| |left;do 2 eexists;exact (toll_stop n z Kz K4 P64 G)].
 destruct (lin3xw2_cover.left_kid n z Kz K4 P64 Q) as [S|R];[left;exact S|right;exact (conj M R)].
Qed.
End Width.
(* AT THE CHAIN'S WIDTH *)
Local Existing Instance lin3ya0_width.w1024.
Theorem toll_kid n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=0 -> KID_toll (level (S n0)) -> lin3ya1_cond.kidStep n0 z \/ lin3xw1_cover.KIDROWS (level (S n0)) \/ lin3xw1_cover.KIDTWO (level (S n0)).
Proof.
 intros Kz Z1 K4 G. assert (K:7<=level (S n0)) by (clear -Kz;lia). pose proof (lin3ya1_gaps.scale64 _ K) as P64.
 destruct (lin3xw1_cover.kid_rest_cover n0 z Kz Z1 K4) as [R|H];[left;exact (R _ _ (toll_stop (S n0) z Kz K4 P64 G))|right].
 destruct G as (_ & _ & _ & Fi & _). destruct (first_no_root _ K Fi) as (N1 & N2). unfold lin3xw1_cover.KIDGAP in H. tauto.
Qed.
Theorem toll_step k : 9<=k -> k mod 4=0 -> KID_toll k -> lin3ex1_levels.stepAt k \/ lin3xw1_cover.KIDROWS k \/ lin3xw1_cover.KIDTWO k.
Proof.
 intros K K4 G. assert (E:level (S (k-5))=k) by (unfold level;clear -K;lia).
 pose proof (toll_kid (k-5) (k-7) ltac:(rewrite E;clear -K;lia) ltac:(clear -K;lia) ltac:(rewrite E;exact K4) ltac:(rewrite E;exact G)) as H. rewrite E in H.
 destruct H as [H|H];[left;exact (lin3ya1_cond.kid_stepAt k K K4 H)|right;exact H].
Qed.
(* the two lists of today without their toll line *)
Definition KIDSTOP10 (k:nat) : Prop := KID_two k \/ GAP_four k \/ (KID_merge_four k /\ quadLeft k).
Definition KIDGAP10 (k:nat) : Prop := KIDSTOP10 k \/ lin3xw1_cover.KIDROWS k \/ lin3xw1_cover.KIDTWO k \/ lin3ya4_cover5.KIDROOT5 k.
Theorem gap10_sub k : KIDGAP10 k -> lin3ya4_cover5.KIDGAP5 k.
Proof. unfold KIDGAP10,KIDSTOP10,lin3ya4_cover5.KIDGAP5,lin3ya4_cover2.KIDSTOP2. tauto. Qed.
Theorem child_step10 k : 9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k \/ KIDGAP10 k.
Proof.
 intros K K4. unfold KIDGAP10,KIDSTOP10. destruct (lin3ya4_cover5.child_step5 k K K4) as [S|G];[left;exact S|]. unfold lin3ya4_cover5.KIDGAP5,lin3ya4_cover2.KIDSTOP2 in G.
 destruct G as [[G|[G|[G|G]]]|G];[tauto|tauto|tauto| |tauto]. pose proof (toll_step k K K4 G). tauto.
Qed.
Definition kidStopF10 (k:nat) : Prop := KID_two k \/ lin3ya1_final.fourGap k \/ (KID_merge_four k /\ rungLeft k).
Definition childGapF10 (k:nat) : Prop := kidStopF10 k \/ lin3ya1_final.kidRowF k \/ lin3xw1_cover.KIDTWO k \/ lin3ya4_cover3.KIDROOT3 k \/ lin3ya1_final.rowDate k.
Theorem final10_sub k : childGapF10 k -> lin3ya1_final.childGapF k.
Proof. unfold childGapF10,kidStopF10,lin3ya1_final.childGapF,lin3ya1_final.kidStopF. tauto. Qed.
Theorem child_final10 k : 9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k \/ childGapF10 k.
Proof.
 intros K K4. unfold childGapF10,kidStopF10. destruct (lin3ya1_final.child_or_gapF k K K4) as [S|G];[left;exact S|]. unfold lin3ya1_final.childGapF,lin3ya1_final.kidStopF in G.
 destruct G as [[G|[G|[G|G]]]|G];[tauto|tauto|tauto| |tauto].
 destruct (toll_step k K K4 G) as [S|[R|R]];[left;exact S| |tauto]. unfold lin3xw1_cover.KIDROWS in R. unfold lin3ya1_final.kidRowF,lin3ya1_final.rowDate. tauto.
Qed.
(* the lists are false at two real levels *)
Theorem gap10_false96 : ~KIDGAP10 96. Proof. intro G. exact (lin3ya4_cover5.gap5_false96 (gap10_sub _ G)). Qed.
Theorem gap10_false288 : ~KIDGAP10 288. Proof. intro G. exact (lin3ya4_cover5.gap5_false288 (gap10_sub _ G)). Qed.
Theorem final10_false96 : ~childGapF10 96. Proof. intro G. exact (lin3ya1_real.child_false96 (final10_sub _ G)). Qed.
Theorem final10_false288 : ~childGapF10 288. Proof. intro G. exact (lin3ya1_real.child_false288 (final10_sub _ G)). Qed.
Theorem strip_false96 : ~(KID_merge_four 96 /\ rungLeft 96). Proof. intro G. apply final10_false96. unfold childGapF10,kidStopF10. tauto. Qed.
Theorem strip_false288 : ~(KID_merge_four 288 /\ rungLeft 288). Proof. intro G. apply final10_false288. unfold childGapF10,kidStopF10. tauto. Qed.

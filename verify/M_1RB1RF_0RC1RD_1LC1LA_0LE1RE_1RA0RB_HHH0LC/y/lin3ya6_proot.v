(* lin3ya6_proot (stage lin3ya6): THE ROOT PART OF THE CHECKER prodB: two classes, each one statement and one test.
     rootDirect : at every stop, a root part with RootLawB (any bottom) and its walk;     rootAgain : the occupied root at C = 3 mod 4, which walks through row two once more (RootLawAgain, front FE).
     directT k C : First, Extra, Void (label not read), occupied at C = 1 mod 4 (low, high, wide: at one or two visits), missing root at an even date (evenW);
     againT  k C : C = 3 mod 4, 2 contact <= 11 X, row two paid or not.
     direct_sound, again_sound : test -> date, scale and statement.  direct_parts, direct_full, again_parts : every root the old product (partsM, wideP) takes is taken.
     evenW : lin3xt2_reg.evenT with the number width an argument (there it is fixed at 1600).   Level a variable, no cap. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From L3 Require lin3xt2_levels lin3xt2_reg lin3xh1_root lin3ya6_one lin3e774_residue lin3xt2_root lin3xt2_even lin3xt2_prod lin3ya8_z_xt2_prod lin3ya8_z_xt2_even lin3ya8_z_xv2_cover lin3xv1_margin lin3exg_test lin3exg_class lin3exf_root lin3ex7_pow lin3ya8_z_xt7_root lin3ya0_z_xh1_reg lin3xh1_contact lin3w43_contact lin3w43_root lin3w48_c_w43_level lin3w43_face.
From L3 Require lin3x05_guard lin3x05_case lin3x05_shape lin3xs4_roots lin3xs4_parts lin3xs4_product lin3ya3_z_xs4_stop lin3e773_lower lin3e772_index lin3e669_origin lin3i08_join lin3ex4_root lin3w48_c_w18_pinch lin3e695_law lin3e696_last lin3e670_initial lin3ya6_parts lin3ya6_two lin3ya6_k3 lin3w22_mid lin3xe3_root.
From L3 Require Import lin3r_rules lin3e221_loop lin3e41_tow lin3e671_law lin3e699_guard lin3e223_place lin3e257_measured lin3y03_num lin3ya0_z_y03_num lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3ya0_width.
Local Open Scope nat_scope.
Local Notation contact := lin3x05_guard.contact.
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Local Notation WalkG := lin3ya8_z_xt2_prod.WalkG.
Local Notation ofOld := lin3ya8_z_xt2_prod.ofOld.
Local Notation RootLawB := lin3ya6_parts.RootLawB.
Local Notation RootLawAgain := lin3ya6_parts.RootLawAgain.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Opaque rootDate lin3e699_guard.lastTurn upperP.
Definition rootDirect (n0 z:nat) : Prop := forall mm,StopOK (S n0) z mm -> exists R,WalkG n0 mm R /\ RootLawB n0 R.
Definition rootAgain (n0 z:nat) : Prop := forall mm,StopOK (S n0) z mm -> exists R,lin3xt2_prod.gF R=FE /\ WalkG n0 mm R /\ RootLawAgain n0 R.
(* the missing root at an even date, any width *)
Definition evenW (wd:lin3ex7_pow.Width) (k:nat) (C:Z) : bool := ((4<=?C)%Z && Z.even C && (@lin3exg_test.dateX wd k C && (@lin3exg_test.geX wd k C 1 8 && @lin3exg_test.leX wd k C 100 1066)))%bool.
Theorem evenW_old k C : lin3xt2_reg.evenT k C=evenW lin3xt2_levels.w4 k C. Proof. reflexivity. Qed.
Section EvenW.
Local Open Scope Z_scope.
Theorem even_ok wd k C : (7<=k)%nat -> evenW wd k C=true -> Z.of_nat (rootDate k)=C /\ (rootDate k mod 2=0)%nat /\ lin3xt2_even.evenBand k /\ (64<=lin3e83_law.pK k).
Proof.
 intros K H. unfold evenW in H. apply andb_prop in H. destruct H as (H & T). apply andb_prop in H. destruct H as (C4 & Ev). apply Z.leb_le in C4.
 apply andb_prop in T. destruct T as (Dt & T). apply andb_prop in T. destruct T as (A & B).
 pose proof (lin3xt2_levels.date_snd wd k C K C4 Dt) as W. rewrite Ev in W.
 pose proof (lin3exf_root.half2 k C K C4) as H2. pose proof (lin3exg_class.a_range k (C/2) true K ltac:(lia) W) as (R0 & R).
 apply (lin3exg_test.ge_snd k C K C4) in A;[|lia|lia]. apply (lin3exg_test.le_snd k C K C4) in B;[|lia|lia].
 apply (lin3exg_test.strict k (C/2) 1 8 K ltac:(lia) ltac:(lia) ltac:(lia) R) in A.
 pose proof (Z.div_mod C 2 ltac:(lia)) as D2. rewrite Zmod_even,Ev in D2.
 assert (V:Z.of_nat (rootDate k)=C) by (rewrite (lin3exg_class.c_form k (C/2) true K ltac:(lia) W);lia).
 assert (E2:(rootDate k mod 2=0)%nat) by exact (lin3exg_class.c_even k (C/2) true K ltac:(lia) W).
 assert (Ps:0<2^lin3e83_law.pK k) by (apply Z.pow_pos_nonneg;lia).
 assert (NL:lin3exg_class.rootNoLaw k).
 { exists (C/2),true. split;[lia|split;[exact W|]]. unfold lin3exg_class.rgapx. split;lia. }
 split;[exact V|]. split;[exact E2|]. split;[|lia].
 split;[destruct (proj1 (lin3exg_class.nolaw_values k K) NL) as [(_ & X)|(O & _)];[exact X|rewrite E2 in O;discriminate O]|].
 set (T:=1066*4^Z.of_nat (lin3e223_place.upperP k)/100).
 pose proof (Z.div_mod (1066*4^Z.of_nat (lin3e223_place.upperP k)) 100 ltac:(lia)) as D. fold T in D. pose proof (Z.mod_pos_bound (1066*4^Z.of_nat (lin3e223_place.upperP k)) 100 ltac:(lia)) as D1.
 pose proof (proj2 (lin3exg_class.top_edge k (C/2) true K ltac:(lia) W 100 1066 T ltac:(lia) ltac:(lia) ltac:(lia))) as X.
 unfold lin3exg_class.top in X. specialize (X ltac:(lia)).
 change (lin3x05_guard.contact k<=T) in X. lia.
Qed.
End EvenW.
Section Law.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation X := (4^Z.of_nat (upperP k))%Z.
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Lemma q7 : 7<=k. Proof. clear - Kz. lia. Qed.
Lemma qB : 2*(8*k+64)<=C. Proof. exact (lin3x05_shape.root_big n z Kz). Qed.
Lemma vis mm : StopOK n z mm -> lin3xs4_parts.Vis n0 mm.
Proof. intros (M & fr & qe & h & [(-> & _)|(-> & J & _)] & _);[left;reflexivity|right;exact (conj eq_refl J)]. Qed.
Lemma law_new R : lin3xs4_roots.RootLawB n0 R -> RootLawB n0 (ofOld n0 R).
Proof. intros L B c At. exact (L B c At). Qed.
Lemma from_old R : (forall mm,lin3xs4_parts.Vis n0 mm -> lin3ya3_z_xs4_product.RootOK n0 mm R) -> lin3xs4_roots.RootLawB n0 R -> rootDirect n0 z.
Proof. intros Ro L mm St. exists (ofOld n0 R). split;[exact (lin3ya8_z_xv2_cover.old_walk n0 z Kz mm R St (Ro mm (vis mm St)))|exact (law_new R L)]. Qed.
Theorem first_direct : lin3e695_law.rootFirst k C -> rootDirect n0 z.
Proof.
 intro F. destruct (lin3w48_c_w18_pinch.root_front k C q7 (root_date k q7) ltac:(pose proof qB;lia)) as (f & Fr).
 exact (from_old _ (fun mm=>lin3ya3_z_xs4_roots.first_root n0 z Kz P64 qB f mm F Fr) (proj2 (lin3xs4_roots.first_law n0 z Kz f F))).
Qed.
Theorem extra_direct : ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> rootDirect n0 z.
Proof.
 intros NF Fu. destruct (lin3w48_c_w18_pinch.root_front k C q7 (root_date k q7) ltac:(pose proof qB;lia)) as (f & Fr).
 exact (from_old _ (fun mm=>lin3ya3_z_xs4_roots.extra_root n0 z Kz P64 qB f mm NF Fu Fr) (proj2 (lin3xs4_roots.extra_law n0 z Kz f NF Fu))).
Qed.
Theorem void_direct : lin3e670_initial.rootEmpty k C -> rootDirect n0 z.
Proof.
 intro Em. destruct (lin3ex4_root.void_front n0 z Kz qB Em) as (g & Fg).
 exact (from_old _ (fun mm=>lin3ya3_z_xs4_roots.void_root n0 z Kz P64 qB g mm Em Fg) (proj2 (lin3xs4_roots.void_law n0 z Kz g Em))).
Qed.
Theorem even_direct : C mod 2=0 -> lin3xt2_even.evenBand k -> rootDirect n0 z.
Proof.
 intros Ev Bd mm St. exists (lin3xt2_even.evenR k). split;[|exact (lin3ya6_parts.even_B n0 q7 Ev (proj1 Bd))].
 exact (lin3ya8_z_xt2_even.even_walk n0 z mm Kz P64 qB ltac:(pose proof (lin3xv1_margin.root_margin3 k q7);lia) Ev Bd (vis mm St)).
Qed.
Theorem one_direct : C mod 4=1 -> lin3w43_root.highPrice k C -> (contact k<=lin3e9_unit.AP (dP (lowD k 3)))%Z -> (contact k<=6*X)%Z -> rootDirect n0 z.
Proof.
 intros M Pr XA X6 mm St. exists (ofOld n0 (lin3xs4_roots.occR n0 F1)). split;[|exact (lin3ya6_parts.occ_one_B n0 q7 M Pr)].
 exact (lin3ya6_two.occ_walk n0 z Kz P64 F1 mm XA (or_introl (conj M X6)) (or_introl (conj M eq_refl)) St).
Qed.
Theorem again_of : C mod 4=3 -> (2*contact k<=11*X)%Z -> rootAgain n0 z.
Proof.
 intros M H mm St. pose proof q7 as K. exists (ofOld n0 (lin3xs4_roots.occR n0 FE)). split;[reflexivity|]. split;[|exact (lin3ya6_k3.three_law n0 z Kz M H)].
 apply (lin3ya6_two.occ_walk n0 z Kz P64 FE mm);[exact (proj2 (proj2 (lin3ya6_k3.three_price k K M (lin3ya6_k3.wide_charge k K H))))|right;exact (conj M H)|right;exact (conj M eq_refl)|exact St].
Qed.
End Law.
(* THE TESTS *)
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition wdE : lin3ex7_pow.Width := {| lin3ex7_pow.wB:=Some (Z.max 1600 (lin3ya0_width.wB)); lin3ex7_pow.wS:=1073741808; lin3ex7_pow.wS_ok:=eq_refl |}.
Definition oneOccT (k:nat) (C:Z) : bool := (C mod 4=?1)%Z &&& (rootT k Low C || rootT k High C || lin3ya0_z_xh1_reg.rootW k C)%bool.
Definition directT (k:nat) (C:Z) : bool := (lin3ya8_z_xt7_root.rootFullT k C || rootT k Void C || oneOccT k C || evenW wdE k C)%bool.
Definition againT (k:nat) (C:Z) : bool := (C mod 4=?3)%Z &&& (lin3ya8_z_xt7_root.rootOccT k C || lin3ya0_z_xh1_reg.rootW k C)%bool.
Lemma mod_at k C a : Z.of_nat (rootDate k)=C -> (C mod 4=?Z.of_nat a)%Z=true -> rootDate k mod 4=a.
Proof. intros V H. apply Z.eqb_eq in H. apply Nat2Z.inj. rewrite Nat2Z.inj_mod,V. exact H. Qed.
Theorem direct_sound n0 z Cz : level (S n0)=z+7 -> directT (level (S n0)) Cz=true ->
 Z.of_nat (rootDate (level (S n0)))=Cz /\ (64<=lin3e83_law.pK (level (S n0)))%Z /\ rootDirect n0 z.
Proof.
 intros Kz H. assert (K:7<=level (S n0)) by (clear - Kz;lia). set (k:=level (S n0)) in *. unfold directT in H. rewrite !Bool.orb_true_iff in H. destruct H as [[[H|H]|H]|H].
 - destruct (lin3ya8_z_xt7_root.root_full_ok k Cz K H) as (V & P & [R|R]);(split;[exact V|]);(split;[exact P|]);cbn [rootP] in R;[exact (first_direct n0 z Kz P R)|exact (extra_direct n0 z Kz P (proj1 R) (proj2 R))].
 - destruct (root_ok k Void Cz K H) as (V & P & R). split;[exact V|]. split;[exact P|]. exact (void_direct n0 z Kz P R).
 - unfold oneOccT in H. apply both in H. destruct H as (M & H). rewrite !Bool.orb_true_iff in H. destruct H as [[H|H]|H].
   + destruct (root_ok k Low Cz K H) as (V & P & R). split;[exact V|]. split;[exact P|]. pose proof (mod_at k Cz 1 V M) as M1. cbn [rootP] in R. cbv zeta in R.
     destruct (lin3x05_case.case_one k K M1 R) as (Cs & X4). 
     apply (one_direct n0 z Kz P M1 (lin3ya6_one.low_high k K R) (lin3x05_guard.case_cap k K Cs)). fold k. pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia)). lia.
   + destruct (root_ok k High Cz K H) as (V & P & R). split;[exact V|]. split;[exact P|]. pose proof (mod_at k Cz 1 V M) as M1. cbn [rootP] in R. cbv zeta in R.
     destruct (lin3w48_c_w43_level.high_facts k K M1 R) as (Pr & XA & X4). apply (one_direct n0 z Kz P M1 Pr XA). fold k. pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia)). lia.
   + destruct (lin3ya0_z_xh1_reg.rootW_ok k Cz K H) as (V & P & R). split;[exact V|]. split;[exact P|]. pose proof (mod_at k Cz 1 V M) as M1.
     destruct (lin3xh1_root.facts_w k K M1 R) as (Pr & XA & X5). apply (one_direct n0 z Kz P M1 Pr XA). fold k. pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia)). 
     change (dP (lowD k 3)) with (dP (lowD k 3)) in X5. clear - X5 H0. lia.
 - destruct (even_ok wdE k Cz K H) as (V & Ev & Bd & P). split;[exact V|]. split;[exact P|]. exact (even_direct n0 z Kz P Ev Bd).
Qed.
Lemma occ_cap k Cz : 7<=k -> (lin3ya8_z_xt7_root.rootOccT k Cz || lin3ya0_z_xh1_reg.rootW k Cz)%bool=true ->
 Z.of_nat (rootDate k)=Cz /\ (64<=lin3e83_law.pK k)%Z /\ (12*Z.of_nat (upperP k)+16+4*contact k<=22*4^Z.of_nat (upperP k))%Z.
Proof.
 intros K H. pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia)) as X0. apply Bool.orb_true_iff in H. destruct H as [H|H].
 - destruct (lin3ya8_z_xt7_root.root_occ_ok k Cz K H) as (V & P & R). split;[exact V|]. split;[exact P|].
   assert (S16:(12*Z.of_nat (upperP k)+16+4*contact k<=16*4^Z.of_nat (upperP k))%Z).
   { assert (XB:(3*Z.of_nat (upperP k)+12<8*4^Z.of_nat (upperP k))%Z) by (pose proof (lin3xe3_root.big_up k K) as B;pose proof (lin3w22_mid.upper_big k K) as U;clear - B U;lia).
     destruct R as [R|[R|R]];cbn [rootP] in R;cbv zeta in R.
     1:unfold lin3x05_case.lowBand in R. 2:unfold lin3w22_mid.midBand in R. 3:unfold lin3w48_c_w43_level.highBand in R.
     all:unfold lin3e774_residue.middle,lin3e774_residue.scale,lin3e772_index.chargeAt in R;cbv zeta in R;rewrite ?lin3i08_join.root_scale in R;
     change (lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) (rootDate k) (lin3e259_index.markerAt 2 (rootDate k))) with (contact k) in R;clear - R X0 XB;lia. }
   clear - S16 X0. lia.
 - destruct (lin3ya0_z_xh1_reg.rootW_ok k Cz K H) as (V & P & R). split;[exact V|]. split;[exact P|].
   unfold lin3xh1_contact.highW,lin3e772_index.chargeAt in R. cbv zeta in R. rewrite lin3i08_join.root_scale in R. exact (proj2 R).
Qed.
Theorem again_sound n0 z Cz : level (S n0)=z+7 -> againT (level (S n0)) Cz=true ->
 Z.of_nat (rootDate (level (S n0)))=Cz /\ (64<=lin3e83_law.pK (level (S n0)))%Z /\ rootDate (level (S n0)) mod 4=3 /\ (2*contact (level (S n0))<=11*4^Z.of_nat (upperP (level (S n0))))%Z /\ rootAgain n0 z.
Proof.
 intros Kz H. assert (K:7<=level (S n0)) by (clear - Kz;lia). unfold againT in H. apply both in H. destruct H as (M & H).
 destruct (occ_cap _ Cz K H) as (V & P & X22). pose proof (mod_at _ Cz 3 V M) as M3.
 assert (X11:(2*contact (level (S n0))<=11*4^Z.of_nat (upperP (level (S n0))))%Z) by (clear - X22;lia).
 split;[exact V|]. split;[exact P|]. split;[exact M3|]. split;[exact X11|]. exact (again_of n0 z Kz P M3 X11).
Qed.
(* INCLUSIONS: the roots of the old product *)
Theorem direct_full k C : lin3ya8_z_xt7_root.rootFullT k C=true -> directT k C=true.
Proof. intro H. unfold directT. rewrite H. reflexivity. Qed.
Theorem direct_plain k r C : (r=First \/ r=FirstOdd \/ r=Extra \/ r=Void) -> rootT k r C=true -> directT k C=true.
Proof.
 intros R H. destruct R as [R|[R|[R|R]]].
 1-3:apply direct_full;apply (lin3ya8_z_xt7_root.keep_full k C r);[tauto|exact H].
 subst r. unfold directT. rewrite H,Bool.orb_true_r. reflexivity.
Qed.
Theorem direct_one k r C : (C mod 4=?1)%Z=true -> (r=Low \/ r=High) -> rootT k r C=true -> directT k C=true.
Proof. intros M [->| ->] H;unfold directT,oneOccT;rewrite M,H;cbv beta iota;rewrite ?Bool.orb_true_r;reflexivity. Qed.
Theorem direct_wide k C : (C mod 4=?1)%Z=true -> lin3ya0_z_xh1_reg.rootW k C=true -> directT k C=true.
Proof. intros M H;unfold directT,oneOccT;rewrite M,H;cbv beta iota;rewrite ?Bool.orb_true_r;reflexivity. Qed.
Theorem again_occ k C : (C mod 4=?3)%Z=true -> lin3ya8_z_xt7_root.rootOccT k C=true -> againT k C=true.
Proof. intros M H. unfold againT. rewrite M,H. reflexivity. Qed.
Theorem again_parts k r C : (C mod 4=?3)%Z=true -> (r=Low \/ r=Mid \/ r=High) -> rootT k r C=true -> againT k C=true.
Proof.
 intros M R H. apply (again_occ k C M). apply (lin3ya8_z_xt7_root.keep_occ k C r R);[|exact H].
 apply Z.eqb_eq in M. rewrite Zodd_mod. apply Zeq_is_eq_bool. pose proof (Z.div_mod C 4 ltac:(lia)). pose proof (Z.div_mod C 2 ltac:(lia)). pose proof (Z.mod_pos_bound C 2 ltac:(lia)). lia.
Qed.
End WidthS.

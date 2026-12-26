(* lin3ya1_roots (stage lin3ya1, by hand): THE ROOT AND ROW COORDINATES as statements in k, and the root test as an ARGUMENT of the product.
   plain_of / odd1_of / odd3_of: the root bands of lin3y03_num.rootP give the three root classes of lin3ya1_parts; no stop is mentioned.  odd3 asks row two paid (secondToll: coupling K3).
   rows_*: the row tests of the base's product give the row statement of each root class.
   rootOccT / rootFullT (lin3xt7: no inner edge) enter as root tests of the product (wideT), so they combine with every stop and every row part, not only with their own branch.  No level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From L3 Require lin3e786_switch lin3e786_test lin3ya3_z_exv_num lin3xs4_rows lin3ya3_z_xs4_tails lin3ya3_z_xs4_four lin3ya3_z_xs4_roots lin3ya3_z_xs4_parts lin3ya3_z_xs4_stop lin3xs4_product lin3xs4_roots lin3e83_law lin3e668_law lin3e671_law lin3e695_law lin3e696_last lin3e670_initial lin3e699_guard lin3xs4_over lin3xh0_reg.
From L3 Require lin3w11_rows lin3exf_size lin3ya0_z_w48_c_w12_level lin3x05_case lin3x05_cross lin3x05_shape lin3x05_site lin3x05_guard lin3w23_marker lin3xo5_root lin3w48_c_w43_level lin3w43_face lin3ex4_root lin3w48_c_w18_pinch lin3x05_pass lin3ya8_z_xt7_root.
From L3 Require Import lin3r_rules lin3e221_loop lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3xe2_num lin3xs6_z_xe2_num lin3ya0_z_xe2_num lin3ya3_z_xe2_num lin3xs4_reg lin3ya3_z_xs4_reg lin3xu1_four lin3ya3_z_xu1_four lin3ya0_free lin3ya1_cond lin3ya1_parts lin3ya1_tests lin3ya3_prod.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Local Notation RootOK := lin3ya3_z_xs4_product.RootOK.
Local Notation RootLaw := lin3ya3_z_xs4_parts.RootLaw.
Local Notation RootLawB := lin3xs4_roots.RootLawB.
Local Notation Vis := lin3ya3_z_xs4_parts.Vis.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Open Scope nat_scope.
Section Level.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Lemma k7r : 7<=k. Proof. clear - Kz. lia. Qed.
Lemma p64 : (64<=lin3e83_law.pK k)%Z. Proof. refine (Z.le_trans _ _ _ _ (lin3exf_size.p_big k k7r)). lia. Qed.
Lemma bigC : 2*(8*k+64)<=C. Proof. exact (lin3x05_shape.root_big n z Kz). Qed.
(* what a root of the old form gives *)
Lemma plain_from R : RootLaw n0 C R -> RootLawB n0 R -> (forall mm,Vis n0 mm -> RootOK n0 mm R) -> rootPlain n0 z.
Proof. intros A B D. split;[exists (lin3xs4_product.rF R);intros mm V;exact (old_rootC n0 z mm C R Kz A (D mm V))|intros mm V;exists R;exact (conj B (D mm V))]. Qed.
Theorem first_of : lin3e695_law.rootFirst k C -> rootPlain n0 z.
Proof.
 intro RP. destruct (lin3w48_c_w18_pinch.root_front k C k7r (lin3e671_law.root_date k k7r) ltac:(pose proof bigC as B;clear - B;lia)) as (f & Fr).
 destruct (lin3xs4_roots.first_law n0 z Kz f RP) as (A & B). apply (plain_from _ A B). intros mm V. exact (lin3ya3_z_xs4_roots.first_root n0 z Kz p64 bigC f mm RP Fr V).
Qed.
Theorem full_of : lin3e696_last.rootFull k C -> ~lin3e695_law.rootFirst k C -> rootPlain n0 z.
Proof.
 intros Fu NF. destruct (lin3w48_c_w18_pinch.root_front k C k7r (lin3e671_law.root_date k k7r) ltac:(pose proof bigC as B;clear - B;lia)) as (f & Fr).
 destruct (lin3xs4_roots.extra_law n0 z Kz f NF Fu) as (A & B). apply (plain_from _ A B). intros mm V. exact (lin3ya3_z_xs4_roots.extra_root n0 z Kz p64 bigC f mm NF Fu Fr V).
Qed.
Theorem void_of : lin3e670_initial.rootEmpty k C -> rootPlain n0 z.
Proof.
 intro RP. destruct (lin3ex4_root.void_front n0 z Kz bigC RP) as (g & Fg). destruct (lin3xs4_roots.void_law n0 z Kz g RP) as (A & B). apply (plain_from _ A B).
 intros mm V. exact (lin3ya3_z_xs4_roots.void_root n0 z Kz p64 bigC g mm RP Fg V).
Qed.
Theorem plain_of r : plainR r=true -> rootP k r -> rootPlain n0 z.
Proof. intros Pl RP. destruct r;try discriminate Pl;cbn [rootP] in RP;cbv zeta in RP;[exact (first_of RP)|exact (first_of RP)|exact (full_of (proj2 RP) (proj1 RP))|exact (void_of RP)]. Qed.
Lemma occ_from f : (exists R,RootLaw n0 (S C) R /\ lin3xs4_product.rF R=f /\ forall mm,Vis n0 mm -> RootOK n0 mm R) -> forall mm,Vis n0 mm -> rootC n0 z (S C) f mm.
Proof. intros (R & A & <- & D) mm V. exact (old_rootC n0 z mm (S C) R Kz A (D mm V)). Qed.
Theorem odd1_of : C mod 4=1 -> lin3x05_case.lowBand k \/ lin3w48_c_w43_level.highBand k -> rootOdd1 n0 z.
Proof.
 intros M RP. pose proof (odd_of n0 z Kz Z1 bigC 1 M (or_introl eq_refl)) as Od. refine (occ_from lin3f27_link.F1 _). destruct RP as [RP|RP].
 - destruct (lin3x05_case.case_one k k7r M RP) as (Cs & X4).
   exact (occ_any n0 z Kz p64 bigC _ (fun U c=>lin3x05_site.occ_site n U c k7r Cs) Od (lin3x05_guard.case_cap k k7r Cs) X4 (or_introl (conj M eq_refl))).
 - destruct (lin3w48_c_w43_level.high_facts k k7r M RP) as (Pr & XA & X4).
   exact (occ_any n0 z Kz p64 bigC _ (lin3w43_face.enter_high n k7r M Pr) Od XA X4 (or_introl (conj M eq_refl))).
Qed.
Theorem odd3_of : C mod 4=3 -> lin3e786_switch.secondToll k=true -> rootP k Low \/ rootP k Mid \/ rootP k High -> rootOdd3 n0 z.
Proof.
 intros M Tl RP. pose proof (odd_of n0 z Kz Z1 bigC 3 M (or_intror eq_refl)) as Od. pose proof (lin3w23_marker.last_marker k k7r p64) as Mq.
 assert (O:lin3x05_cross.occRoot k).
 { destruct RP as [RP|[RP|RP]];cbn [rootP] in RP.
   - exact (lin3x05_shape.occ_root_low n z Kz M RP Tl Mq). - exact (lin3x05_shape.occ_root_middle n z Kz M RP Tl Mq). - exact (lin3xo5_root.occ_root_high n z Kz M RP Tl Mq). }
 destruct O as (Cs & X4 & _). refine (occ_from lin3f27_link.FE _).
 exact (occ_any n0 z Kz p64 bigC _ (fun U c=>lin3x05_site.occ_site n U c k7r Cs) Od (lin3x05_guard.case_cap k k7r Cs) X4 (or_intror (conj M eq_refl))).
Qed.
(* odd1 reads the same row two as plain: at C = 1 mod 4 the later reading date changes nothing *)
Theorem rows_odd1 : C mod 4=1 -> (forall f,rowsC n0 z C f) -> rowsOdd1 n0 z.
Proof.
 intros M H. destruct (H lin3f27_link.F1) as (w2 & f2 & tl & S2 & So & T1 & T2). exists w2,f2,tl. split;[|exact (conj So (conj T1 T2))].
 exact (lin3xs4_rows.second_law_one n0 w2 (c12 n0 bigC) ltac:(rewrite M;discriminate) S2).
Qed.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Notation X := (scaleT k).
Definition secTail (F:Z) (t:ProdLevel) : bool := secT k X F (fst (pTwo t)) (snd (pTwo t)) &&& tailT k z X (fst (pTwo t)) (secF (fst (pTwo t)) (snd (pTwo t))) (pRows t).
Theorem rows_plain F t : Z.of_nat (finalK k)=F -> secTail F t=true -> forall f,rowsC n0 z C f.
Proof.
 intros EF H f. unfold secTail in H. apply both in H. destruct H as (Se & Tl). destruct (sec_ok n0 z Kz Z1 _ _ _ EF Se) as (E2 & w2 & S2 & So). destruct (tail_ok n0 z Kz _ _ _ E2 Tl) as (T1 & T2).
 do 3 eexists. exact (conj S2 (conj (So f) (conj T1 T2))).
Qed.
Theorem rows_zero F U rows : Z.of_nat (finalK k)=F -> zeroT2M k z X F U rows=true -> rowsB n0 z.
Proof.
 intros EF Rw. pose proof (scale_ok k) as EX. unfold zeroT2M in Rw. cbv zeta in Rw. do 2 (apply both in Rw;let A:=fresh "R" in destruct Rw as (Rw & A)). apply front_ok in Rw. rewrite rest_eq in R.
 destruct (lin3ya3_z_exv_num.zero_facts_short k _ _ _ k7r EX EF R0) as (E2 & Zt & _ & Ch). pose proof (proj2 (lin3e786_test.second_train k k7r) Ch) as Tp. eexists. split.
 - intros R' Lb'. exact (lin3ya3_z_xs4_tails.zero_entry n0 z Kz R' _ _ _ _ _ EX E2 Zt Tp R Z1 (Z.le_refl _) Lb').
 - intro f. exact (lin3ya3_z_xs4_four.zero_rows_free n0 z Kz Z1 f _ _ _ _ _ EX E2 Zt R Rw).
Qed.
(* an occupied root at C = 3 mod 4: row two paid, reading date one later; the row law asks the contact bound that the root band gives *)
Theorem rows_odd3 F t : Z.of_nat (finalK k)=F -> C mod 4=3 -> rootP k Low \/ rootP k Mid \/ rootP k High -> (match snd (pTwo t) with SPaid => true | _ => false end)=true -> secTail F t=true ->
 rootOdd3 n0 z /\ rowsOdd3 n0 z.
Proof.
 intros EF M RP Pk H. unfold secTail in H. destruct (snd (pTwo t)) eqn:Kd;try discriminate Pk. apply both in H. destruct H as (Se & Tl2).
 pose proof k7r as K. pose proof (scale_ok k) as EX. pose proof Se as Se'. cbn [secT] in Se. apply both in Se. destruct Se as (B & T). rewrite cut_e in T.
 destruct (second_paid k X F _ K EX EF B T) as (V2 & S2 & _).
 assert (Tl:lin3e786_switch.secondToll k=true).
 { destruct (lin3ya0_z_w48_c_w12_level.cut_facts k 0 (Z.to_nat (fst (pTwo t))) (S (finalK k)) (fst (pTwo t)) (F+1)%Z X K EX ltac:(clear - V2;lia) ltac:(clear - EF;lia) T) as (h & Eh & S0 & H1 & _).
   exact (proj1 (proj2 (proj2 (lin3w11_rows.second_cut k h K S0 H1)))). }
 split;[exact (odd3_of M Tl RP)|]. pose proof (lin3w23_marker.last_marker k K p64) as Mq.
 assert (O:lin3x05_cross.occRoot k).
 { destruct RP as [RP|[RP|RP]];cbn [rootP] in RP.
   - exact (lin3x05_shape.occ_root_low n z Kz M RP Tl Mq). - exact (lin3x05_shape.occ_root_middle n z Kz M RP Tl Mq). - exact (lin3xo5_root.occ_root_high n z Kz M RP Tl Mq). }
 destruct O as (_ & X4 & _). destruct (tail_ok n0 z Kz _ _ _ V2 Tl2) as (T1 & T2).
 exists (lin3x05_pass.secondOcc k). do 2 eexists. split;[exact (lin3xs4_rows.second_law_three n0 z Kz Z1 S2 Tl)|]. split;[|exact (conj T1 T2)].
 exact (lin3ya3_z_xs4_four.second_ok_occ n0 z Kz Z1 lin3f27_link.FE X F _ ltac:(discriminate) ltac:(pose proof bigC as Bg;clear - Bg;lia) M X4 EX EF V2 T B).
Qed.
End WidthS.
End Level.

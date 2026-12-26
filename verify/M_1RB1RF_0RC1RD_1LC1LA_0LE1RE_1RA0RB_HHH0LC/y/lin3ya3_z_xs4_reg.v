(* lin3ya3_z_xs4_reg: lin3xs4_reg over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3e20_zone lin3e223_place lin3e257_measured lin3e41_tow lin3e504_hist lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3e786_switch lin3e83_law lin3e9_unit lin3ex4_pass lin3ex4_root lin3f27_link lin3w23_marker lin3w41_band lin3w43_face lin3w48_c_w12_level lin3w48_c_w18_pinch lin3ya0_z_w48_c_w24_two lin3w48_c_w43_level lin3ya0_z_w54_wfast lin3x05_case lin3x05_cross lin3x05_guard lin3x05_shape lin3x05_site lin3ya0_z_xd7_root lin3ya0_z_xd9_reg lin3ya0_z_xe0_reg lin3xs6_z_xe2_num lin3xe2_reg lin3xe2_rows lin3ya0_z_xe6_odd lin3ya3_z_xe6_odd lin3ya0_z_xf5_kid lin3ya0_z_xg0_reg lin3xs6_z_xg0_rest lin3ya0_z_xh1_reg lin3xh1_root lin3ya0_z_xi9_reg lin3ya0_z_xm8_reg lin3xo5_root lin3ya0_z_xp0_reg lin3xp1_reg lin3ya0_z_xp1_reg lin3xp1_stop lin3ya3_z_xs4_more lin3ya3_z_xs4_parts lin3xs4_product lin3ya3_z_xs4_product lin3xs4_roots lin3ya3_z_xs4_roots lin3xs4_rows lin3ya3_z_xs4_rows lin3ya3_z_xs4_stop lin3xs4_tails lin3ya3_z_xs4_tails lin3ya0_z_y03_gap lin3y04_switch.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3xe2_num lin3xs6_z_xe2_num lin3ya0_z_xe2_num lin3ya3_z_xe2_num.
From L3 Require lin3ya0_width lin3ya3_z_xt3_floorodd.
From L3 Require Import lin3xs4_reg.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Local Notation F1 := lin3f27_link.F1.
Definition pinchStop (n0:nat) (Q:Z) : bool := let k:=level (S n0) in
 if lin3ya0_z_xm8_reg.twoLeanT k Q then true else if lin3ya0_z_xp0_reg.threeWideT k Q then true else
 if lin3xp1_reg.mod8T k &&& lin3ya0_z_xp1_reg.oneAnyT k Q then true else if lin3ya0_z_xi9_reg.shortS k Q then true else lin3ya0_z_xg0_reg.gapT4 k Q &&& lin3y04_switch.leftT (S (S n0)) Q.
Definition foldStop (n0:nat) (Q:Z) : bool := let k:=level (S n0) in
 if stopT k ThreeLean Q then true else if lin3ya0_z_xp0_reg.threeWideT k Q then true else if lin3ya0_z_xi9_reg.shortS k Q then true else if lin3ya0_z_xd9_reg.mergeT k Q then true else lin3ya0_z_xe0_reg.lateT k Q.
Definition goneStop (n0:nat) (s:stopKind) (Q:Z) : bool := let k:=level (S n0) in (if m2 k then true else m3 k) &&& stopT k s Q &&& lin3ya0_z_xf5_kid.overT k Q.
Definition oneStop (n0:nat) (s:stopKind) (Q:Z) : bool := let k:=level (S n0) in
 if bandK s then goneStop n0 s Q else if lin3ex4_pass.stopR k s &&& stopT k s Q then true else if m2 k then pinchStop n0 Q else m3 k &&& foldStop n0 Q.
Definition twoStop (n0:nat) (s:stopKind) (Q:Z) : bool := let k:=level (S n0) in
 bandK s &&& (if m2 k then true else m3 k) &&& stopT k s Q &&& lin3ya0_z_y03_gap.liftT k Q.
Definition secT (k:nat) (X F U:Z) (kd:secKind) : bool := match kd with
 | SPaid => bigT k U &&& cutE (direct k X 0) U (F+1)%Z X
 | SOdd => if oddF k X F U then true else if lin3ya0_z_xe6_odd.oddAF k X F U then true else lin3ya3_z_xt3_floorodd.odd20F k X F U
 | SEven => lin3ya0_z_w54_wfast.evenRowE k (direct k X 0) U (F+1)%Z X
 | STight => (2*(8*Z.of_nat k+64)<=?U)%Z &&& paidF k X F U
 | SZero => false end.
Definition tailT (k z:nat) (X U2:Z) (f2:lin3f27_link.front) (rows:list (Z*rkind)) : bool := match rows with nil => false | (U3,k3)::us =>
 let M4:=((U3-9)/4)%Z in let vs:=lin3xe2_reg.fill (S z) M4 us in let M3:=((U2-9)/4)%Z in let f3:=nextF f2 U3 M3 k3 in let tb:=table k X (3+z) in
 (9<=?U2)%Z &&& thirdT k X U3 M3 k3 (getE k X tb 1) &&& lin3xe2_reg.endT f3 (upF f3 M4 vs) &&& upT k X (getE k X tb) 0 M4 vs end.
Definition occOne (one:bool) (k:nat) (X:Z) (r:rootKind) (C F U:Z) (kd:secKind) : bool :=
 secT k X F U kd &&& (if rootT k r C then (match r with Low | High => true | _ => false end) else one &&& (match r with High => true | _ => false end) &&& lin3ya0_z_xh1_reg.rootW k C).
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation upperP := lin3e223_place.upperP.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Notation RootLaw := lin3ya3_z_xs4_parts.RootLaw.
Local Notation RootLawB := lin3xs4_roots.RootLawB.
Local Notation RootOK := lin3ya3_z_xs4_product.RootOK.
Local Notation SecondLaw := lin3ya3_z_xs4_parts.SecondLaw.
Local Notation SecondOK := lin3ya3_z_xs4_parts.SecondOK.
Local Notation TailLaw := lin3ya3_z_xs4_parts.TailLaw.
Local Notation RestOK := lin3ya3_z_xs4_parts.RestOK.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation mark k := (lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k))).
Section Level.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation X := (scaleT k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Lemma k7 : 7<=k. Proof. clear - Kz. lia. Qed.
Lemma route_ok : (if m2 k then true else m3 k)=true -> k mod 4=2 \/ k mod 4=3.
Proof. unfold m2,m3. destruct (Nat.eqb_spec (k mod 4) 2) as [E|_];intro H;[left;exact E|right;exact (proj1 (Nat.eqb_eq _ _) H)]. Qed.
Lemma band_ok s : bandK s=true -> stopP k s -> lin3w41_band.liftFour k q.
Proof. intros B SP. destruct s;try discriminate B;cbn [stopP] in SP;cbv zeta in SP;[exact (lin3w41_band.lift_wide _ _ SP)|exact SP]. Qed.
Lemma of_pass s : (exists M fr qe h,lin3ya3_z_xs4_stop.onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h) -> s=true -> StopOK n z (S q).
Proof. intros (M & fr & qe & h & A & B) _. exact (lin3ya3_z_xs4_more.ok_one n z M fr qe h A B). Qed.
Theorem one_stop s Q : oneStop n0 s Q=true -> Z.of_nat q=Q /\ (C<q -> 2*(8*k+64)<=C -> StopOK n z (S q)).
Proof.
 intro H. pose proof k7 as K. unfold oneStop,goneStop,pinchStop,foldStop in H. cbv zeta in H. destruct (bandK s) eqn:B.
 - apply both in H. destruct H as (H & Ov). apply both in H. destruct H as (Rt & St). destruct (stop_ok k s Q K St) as (VQ & SP). split;[exact VQ|]. intros Cq Big.
   apply (lin3ya3_z_xs4_more.ok_gone n0 z Kz Z1 P64 (route_ok Rt) (band_ok s B SP) Cq Big). exact (lin3ya0_z_xf5_kid.over_ok k Q K P64 ltac:(clear - VQ Cq;lia) VQ Ov).
 - destruct (lin3ex4_pass.stopR k s &&& stopT k s Q) eqn:E1.
   { apply both in E1. destruct E1 as (R & St). destruct (stop_ok k s Q K St) as (VQ & SP). split;[exact VQ|]. intros _ _. exact (lin3ya3_z_xs4_more.ok_old n0 z s Kz Z1 P64 R SP). }
   clear E1. destruct (m2 k) eqn:M2.
   + pose proof (proj1 (Nat.eqb_eq _ _) M2) as Mk.
     destruct (lin3ya0_z_xm8_reg.twoLeanT k Q) eqn:E2.
     { destruct (lin3ya0_z_xm8_reg.two_lean_ok k Q K E2) as (VQ & Tw). split;[exact VQ|]. intros _ _. exact (of_pass _ (lin3ya3_z_xs4_more.two_lean_stop n0 z Kz Z1 P64 Mk Tw) eq_refl). }
     destruct (lin3ya0_z_xp0_reg.threeWideT k Q) eqn:E3.
     { destruct (lin3ya0_z_xp0_reg.three_wide_ok k Q K E3) as (VQ & Tw). split;[exact VQ|]. intros _ _. exact (of_pass _ (lin3ya3_z_xs4_more.strip_stop n0 z Kz Z1 Mk Tw) eq_refl). }
     destruct (lin3xp1_reg.mod8T k &&& lin3ya0_z_xp1_reg.oneAnyT k Q) eqn:E4.
     { apply both in E4. destruct E4 as (M8 & E4). destruct (lin3ya0_z_xp1_reg.one_any_ok k Q K E4) as (VQ & Tw). destruct (lin3xp1_reg.mod8_ok _ M8) as (M8' & _). split;[exact VQ|]. intros _ _.
       exact (of_pass _ (lin3ya3_z_xs4_more.one_any_stop n0 z Kz Z1 P64 Mk (lin3xp1_stop.turns_even n M8' K) Tw) eq_refl). }
     destruct (lin3ya0_z_xi9_reg.shortS k Q) eqn:E5.
     { destruct (lin3ya0_z_xi9_reg.short_ok k Q K E5) as (VQ & Bd). split;[exact VQ|]. intros _ _. refine (of_pass _ _ eq_refl). do 4 eexists. exact (lin3ya3_z_xs4_more.pinch_short_pass n0 z Kz Z1 Mk Bd). }
     apply both in H. destruct H as (Gp & Lf).
     destruct (lin3ya0_z_xg0_reg.gap_ok k Q K Gp) as (G & Qv). destruct (lin3xs6_z_xg0_rest.gap_facts n _ K G) as (Lt & S0 & Bd & Co).
     assert (VQ:Z.of_nat q=Q) by (rewrite Lt;exact Qv). rewrite <-Lt in S0,Bd,Co. split;[exact VQ|]. intros _ _.
     exact (of_pass _ (lin3ya3_z_xs4_more.switch_pass n0 z Kz Z1 P64 Mk S0 Bd Co (lin3y04_switch.left_ok _ _ _ VQ Lf)) eq_refl).
   + apply both in H. destruct H as (M3 & H). pose proof (proj1 (Nat.eqb_eq _ _) M3) as Mk.
     destruct (stopT k ThreeLean Q) eqn:E2.
     { destruct (stop_ok k ThreeLean Q K E2) as (VQ & SP). split;[exact VQ|]. intros _ _. exact (of_pass _ (lin3ya3_z_xs4_more.lean_stop_pass n0 z Kz Z1 Mk SP) eq_refl). }
     destruct (lin3ya0_z_xp0_reg.threeWideT k Q) eqn:E3.
     { destruct (lin3ya0_z_xp0_reg.three_wide_ok k Q K E3) as (VQ & Tw). split;[exact VQ|]. intros _ _. exact (of_pass _ (lin3ya3_z_xs4_more.fold_strip_stop n0 z Kz Z1 Mk Tw) eq_refl). }
     destruct (lin3ya0_z_xi9_reg.shortS k Q) eqn:E5.
     { destruct (lin3ya0_z_xi9_reg.short_ok k Q K E5) as (VQ & Bd). split;[exact VQ|]. intros _ _. refine (of_pass _ _ eq_refl). do 4 eexists. exact (lin3ya3_z_xs4_more.fold_short_pass n0 z Kz Z1 Mk Bd). }
     destruct (lin3ya0_z_xd9_reg.mergeT k Q) eqn:E4.
     { destruct (lin3ya0_z_xd9_reg.mergeT_ok k Q K E4) as (VQ & S0 & Bd). split;[exact VQ|]. intros _ _. exact (of_pass _ (lin3ya3_z_xs4_more.merged_stop_pass n0 z Kz Z1 Mk S0 Bd) eq_refl). }
     destruct (lin3ya0_z_xe0_reg.lateT_ok k Q K H) as (VQ & S0 & Bd). split;[exact VQ|]. intros _ _. exact (of_pass _ (lin3ya3_z_xs4_more.late_stop_pass n0 z Kz Z1 Mk P64 S0 Bd) eq_refl).
Qed.
Theorem two_stop s Q : twoStop n0 s Q=true -> Z.of_nat q=Q /\ (C<q -> StopOK n z (S (S q)) /\ 0<mark k).
Proof.
 intro H. pose proof k7 as K. unfold twoStop in H. cbv zeta in H. apply both in H. destruct H as (H & Lt). apply both in H. destruct H as (H & St). apply both in H. destruct H as (B & Rt).
 destruct (stop_ok k s Q K St) as (VQ & SP). split;[exact VQ|]. intro Cq. pose proof (lin3ya0_z_y03_gap.lift_ok k Q K P64 VQ Lt) as Pos.
 split;[|exact Pos]. exact (lin3ya3_z_xs4_more.ok_lift n0 z Kz Z1 (route_ok Rt) (band_ok s B SP) Cq Pos).
Qed.
Hypothesis Zb : (Z.of_nat z+16<=Z.of_nat z+16)%Z.
Hypothesis Big : 2*(8*k+64)<=C.
Theorem plain_root r Cz : plainR r=true -> rootT k r Cz=true ->
 exists R,RootLaw n0 C R /\ RootLawB n0 R /\ forall mm,lin3ya3_z_xs4_parts.Vis n0 mm -> RootOK n0 mm R.
Proof.
 intros Pl Ro. pose proof k7 as K. destruct (root_ok k r Cz K Ro) as (_ & _ & RP).
 destruct (lin3w48_c_w18_pinch.root_front k C K (lin3e671_law.root_date k K) ltac:(clear - Big;lia)) as (f & Fr).
 destruct r;try discriminate Pl;cbn [rootP] in RP;cbv zeta in RP.
 - exists (lin3ya3_z_xs4_roots.firstR n0 f). destruct (lin3xs4_roots.first_law n0 z Kz f RP) as (A & B). split;[exact A|]. split;[exact B|]. intros mm V. exact (lin3ya3_z_xs4_roots.first_root n0 z Kz P64 Big f mm RP Fr V).
 - exists (lin3ya3_z_xs4_roots.firstR n0 f). destruct (lin3xs4_roots.first_law n0 z Kz f RP) as (A & B). split;[exact A|]. split;[exact B|]. intros mm V. exact (lin3ya3_z_xs4_roots.first_root n0 z Kz P64 Big f mm RP Fr V).
 - destruct RP as (NF & Fu). exists (lin3ya3_z_xs4_roots.extraR n0 f). destruct (lin3xs4_roots.extra_law n0 z Kz f NF Fu) as (A & B). split;[exact A|]. split;[exact B|]. intros mm V. exact (lin3ya3_z_xs4_roots.extra_root n0 z Kz P64 Big f mm NF Fu Fr V).
 - destruct (lin3ex4_root.void_front n0 z Kz Big RP) as (g & Fg). exists (lin3ya3_z_xs4_roots.voidR n0 g). destruct (lin3xs4_roots.void_law n0 z Kz g RP) as (A & B). split;[exact A|]. split;[exact B|]. intros mm V. exact (lin3ya3_z_xs4_roots.void_root n0 z Kz P64 Big g mm RP Fg V).
Qed.
Lemma odd_of a : C mod 4=a -> a=1 \/ a=3 -> C mod 2=1.
Proof. intros M A. pose proof (Nat.div_mod_eq C 4). pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). clear - M A H H0 H1. lia. Qed.
Lemma occ_any f : lin3w43_face.enterOcc n -> C mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z -> lin3ya3_z_xs4_roots.occFront n0 f ->
 exists R,RootLaw n0 (S C) R /\ lin3xs4_product.rF R=f /\ forall mm,lin3ya3_z_xs4_parts.Vis n0 mm -> RootOK n0 mm R.
Proof.
 intros En Od XA X4 Ff. exists (lin3ya3_z_xs4_roots.occR n0 f). split;[exact (lin3xs4_roots.occ_law n0 f En)|]. split;[reflexivity|]. intros mm V.
 apply (lin3ya3_z_xs4_roots.occ_root n0 z Kz P64 Big f mm Od XA);[clear - X4;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia) ltac:(lia));lia|exact Ff|].
 destruct V as [E|(E & Pos)];[left;exact E|right;exact (conj E (conj Pos X4))].
Qed.
Theorem occ_one_root r Cz : (match r with Low | High => true | _ => false end)=true -> rootT k r Cz=true -> C mod 4=1 ->
 exists R,RootLaw n0 (S C) R /\ lin3xs4_product.rF R=F1 /\ forall mm,lin3ya3_z_xs4_parts.Vis n0 mm -> RootOK n0 mm R.
Proof.
 intros Pl Ro M. pose proof k7 as K. destruct (root_ok k r Cz K Ro) as (_ & _ & RP). pose proof (odd_of 1 M (or_introl eq_refl)) as Od.
 destruct r;try discriminate Pl;cbn [rootP] in RP;cbv zeta in RP.
 - destruct (lin3x05_case.case_one k K M RP) as (Cs & X4).
   exact (occ_any F1 (fun U c=>lin3x05_site.occ_site n U c K Cs) Od (lin3x05_guard.case_cap k K Cs) X4 (or_introl (conj M eq_refl))).
 - destruct (lin3w48_c_w43_level.high_facts k K M RP) as (Pr & XA & X4).
   exact (occ_any F1 (lin3w43_face.enter_high n K M Pr) Od XA X4 (or_introl (conj M eq_refl))).
Qed.
Theorem occ_wide_root Cz : lin3ya0_z_xh1_reg.rootW k Cz=true -> C mod 4=1 ->
 exists R,RootLaw n0 (S C) R /\ lin3xs4_product.rF R=F1 /\ RootOK n0 (S q) R.
Proof.
 intros Ro M. pose proof k7 as K. destruct (lin3ya0_z_xh1_reg.rootW_ok k Cz K Ro) as (_ & _ & W). destruct (lin3xh1_root.facts_w k K M W) as (Pr & XA & X5).
 exists (lin3ya3_z_xs4_roots.occR n0 F1). split;[exact (lin3xs4_roots.occ_law n0 F1 (lin3w43_face.enter_high n K M Pr))|]. split;[reflexivity|].
 exact (lin3ya3_z_xs4_roots.occ_root n0 z Kz P64 Big F1 (S q) (odd_of 1 M (or_introl eq_refl)) XA X5 (or_introl (conj M eq_refl)) (or_introl eq_refl)).
Qed.
Theorem occ_three_root r Cz : (match r with Low | Mid | High => true | _ => false end)=true -> rootT k r Cz=true -> C mod 4=3 -> lin3e786_switch.secondToll k=true ->
 exists R,RootLaw n0 (S C) R /\ lin3xs4_product.rF R=lin3f27_link.FE /\ forall mm,lin3ya3_z_xs4_parts.Vis n0 mm -> RootOK n0 mm R.
Proof.
 intros Pl Ro M Tl. pose proof k7 as K. destruct (root_ok k r Cz K Ro) as (_ & _ & RP). pose proof (odd_of 3 M (or_intror eq_refl)) as Od.
 pose proof (lin3w23_marker.last_marker k K P64) as Mq.
 assert (O:lin3x05_cross.occRoot k).
 { destruct r;try discriminate Pl;cbn [rootP] in RP;cbv zeta in RP.
   - exact (lin3x05_shape.occ_root_low n z Kz M RP Tl Mq). - exact (lin3x05_shape.occ_root_middle n z Kz M RP Tl Mq). - exact (lin3xo5_root.occ_root_high n z Kz M RP Tl Mq). }
 destruct O as (Cs & X4 & _).
 exact (occ_any lin3f27_link.FE (fun U c=>lin3x05_site.occ_site n U c K Cs) Od (lin3x05_guard.case_cap k K Cs) X4 (or_intror (conj M eq_refl))).
Qed.
Theorem sec_ok F U kd : Z.of_nat (finalK k)=F -> secT k X F U kd=true ->
 Z.of_nat (horizonX k)=U /\ exists w2,SecondLaw n0 C w2 /\ forall f,SecondOK n0 z f w2 (secF U kd).
Proof.
 intros EF T. pose proof k7 as K. pose proof (scale_ok k) as EX.
 assert (S2:forall f2 w2,lin3xs6_z_xe2_num.secondIs k U f2 w2 -> Z.of_nat (horizonX k)=U /\ exists w2,SecondLaw n0 C w2 /\ forall f,SecondOK n0 z f w2 f2).
 { intros f2 w2 W. split;[exact (proj1 W)|]. exists w2. split;[exact (lin3ya3_z_xs4_rows.second_law n0 z Kz U f2 w2 W)|]. intro f. exact (lin3ya3_z_xs4_rows.second_ok n0 z f U f2 w2 W). }
 destruct kd;cbn [secT secF] in T|-*;[| | | |discriminate T].
 - apply both in T. destruct T as (B & T). rewrite cut_e in T. exact (S2 _ _ (second_paid k X F U K EX EF B T)).
 - destruct (oddF k X F U) eqn:O.
   + rewrite odd_eq in O. exact (S2 _ _ (second_unpaid k U _ (lin3ya0_z_xd7_root.low_odd k X F U K EX EF O))).
   + destruct (lin3ya0_z_xe6_odd.oddAF k X F U) eqn:O2.
     * rewrite lin3ya0_z_xe6_odd.oddA_eq in O2. exact (S2 _ _ (second_unpaid k U _ (lin3ya0_z_xe6_odd.low_oddA k X F U K EX EF O2))).
     * rewrite lin3ya3_z_xt3_floorodd.odd20_eq in T. exact (S2 _ _ (second_unpaid k U _ (lin3ya3_z_xe6_odd.low_oddA k X F U K EX EF T))).
 - rewrite lin3ya0_z_w54_wfast.evenRow_e in T. exact (S2 _ _ (second_unpaid k U _ (lin3ya0_z_xd7_root.low_even2 k X F U K EX EF T))).
 - apply both in T. destruct T as (B2 & T). apply Z.leb_le in B2. rewrite paid_eq in T.
   destruct (lin3ya0_z_w48_c_w24_two.paid_facts k X F U K EX EF T) as (V2 & Tl & Ok & J5 & Ends). split;[exact V2|].
   eexists. split;[exact (lin3xs4_rows.second_law_tight n0 z Kz Ok Tl)|]. intro f. exact (lin3ya3_z_xs4_rows.second_ok_tight n0 z Kz Z1 f U V2 B2 J5 Ends).
Qed.
Theorem tail_ok U2 f2 rows : Z.of_nat (horizonX k)=U2 -> tailT k z X U2 f2 rows=true -> TailLaw n0 z (lin3xe2_rows.tailX k z) /\ RestOK n0 z f2 (lin3xe2_rows.tailX k z).
Proof.
 intros E2 T. pose proof k7 as K. pose proof (scale_ok k) as EX. unfold tailT in T. destruct rows as [|[U3 k3] us];[discriminate T|]. cbv zeta in T. rewrite get_eq in T.
 apply both in T. destruct T as (T & Tu). apply both in T. destruct T as (T & Te). apply both in T. destruct T as (N9 & T3). apply Z.leb_le in N9.
 destruct (third_row k X U3 _ k3 K EX (lin3w48_c_w12_level.length_at _ _ E2 ltac:(clear - E2 N9;lia)) T3) as (O3 & V3 & N3 & Fr3).
 pose proof (lin3w48_c_w12_level.length_at _ _ V3 N3) as E4.
 destruct (up_list k X _ K ltac:(clear - Kz Zb;lia) EX (fun j=>get_eq k X (3+z) j) (lin3xe2_reg.fill (S z) ((U3-9)/4)%Z us) 0 _ (nextF f2 U3 ((U2-9)/4)%Z k3) ltac:(rewrite lin3xe2_reg.fill_len;clear - Kz;lia) E4 Tu) as (Ou & Ru).
 rewrite lin3xe2_reg.fill_len in Ou,Ru.
 assert (O:lin3xe2_rows.okTail k z) by (split;[exact O3|intros i Hi;exact (Ou i ltac:(clear - Hi;lia))]).
 split;[exact (lin3xs4_tails.tail_law n0 z Kz O)|].
 refine (lin3ya3_z_xs4_tails.rest_ok n0 z Kz f2 _ O (lin3ya3_z_xs4_tails.rows_tail n0 z Kz (f2,3) _ _ (Fr3 f2) Ru) _).
 intro g. exact (lin3xe2_reg.end_ok _ _ g Te).
Qed.
End Level.
End WidthS.

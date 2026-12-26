From BusyCoq Require BB62 TM.
From L3 Require lin3e20_zone lin3e223_place lin3e257_budget lin3e257_measured lin3e41_tow lin3e504_hist lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3ex4_pass lin3ex4_root lin3f27_link lin3i22_rear lin3i42_link lin3i48_level lin3r_rules lin3v05_end lin3w11_rows lin3w12_rowg lin3w23_marker lin3w41_band lin3w43_face lin3w48_c_w12_level lin3w48_c_w18_low lin3w48_c_w18_pinch lin3w48_c_w24_two lin3w48_c_w43_level lin3w48_fast lin3w54_wfast lin3x05_case lin3x05_cross lin3x05_guard lin3x05_pass lin3x05_shape lin3x05_site lin3xd7_root lin3xd9_reg lin3xe0_reg lin3xe2_num lin3xe2_reg lin3xe2_rows lin3xe6_odd lin3xf5_kid lin3xg0_reg lin3xg0_rest lin3xh1_reg lin3xh1_root lin3xi2_face lin3xi2_num lin3xi9_reg lin3xm8_reg lin3xo5_root lin3xp0_reg lin3xp1_reg lin3xp1_stop lin3xp7_gone lin3xs4_more lin3xs4_parts lin3xs4_product lin3xs4_roots lin3xs4_rows lin3xs4_stop lin3xs4_tails lin3y03_gap lin3y04_switch.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3w48_fast.
From L3 Require Import lin3xe2_num.
From L3 Require lin3ya3_vocab.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Local Notation F1 := lin3f27_link.F1.
(* 2026-12-25: the vocabulary (table type, kinds, small facts) lives in lin3ya3_vocab; these are only its names, so that lin3xs4_reg.ProdLevel etc. stay readable *)
Notation secKind := lin3ya3_vocab.secKind.
Notation SPaid := lin3ya3_vocab.SPaid.
Notation SOdd := lin3ya3_vocab.SOdd.
Notation SEven := lin3ya3_vocab.SEven.
Notation STight := lin3ya3_vocab.STight.
Notation SZero := lin3ya3_vocab.SZero.
Notation ProdLevel := lin3ya3_vocab.ProdLevel.
Notation Build_ProdLevel := lin3ya3_vocab.Build_ProdLevel.
Notation pS := lin3ya3_vocab.pS.
Notation pR := lin3ya3_vocab.pR.
Notation pQ := lin3ya3_vocab.pQ.
Notation pC := lin3ya3_vocab.pC.
Notation pTwo := lin3ya3_vocab.pTwo.
Notation pRows := lin3ya3_vocab.pRows.
Notation bandK := lin3ya3_vocab.bandK.
Notation m2 := lin3ya3_vocab.m2.
Notation m3 := lin3ya3_vocab.m3.
Notation plainR := lin3ya3_vocab.plainR.
Notation secF := lin3ya3_vocab.secF.
Notation mod_nat := lin3ya3_vocab.mod_nat.
Notation route_ok := lin3ya3_vocab.route_ok.
Notation c12 := lin3ya3_vocab.c12.
(* lin3xs4_reg (gen_reg.py, stage lin3xs4): THE PRODUCT CHECKER of a regular level (pinch or fold).  n0 = level - 5, z = level - 7; every test takes the LEVEL VALUE k = level (S n0).
   A table names a stop, a root kind, the dates, and a list of rows, each with its own kind; the checker tests every part BY ITSELF.  No list of combinations.
   What it still refuses as a combination: an occupied root (Low / Mid / High) with a zero second row; an occupied root at C = 3 mod 4 with a second row that is not paid; the wide contact (4 to 5.5 of 4^P) under a stop with two visits. *)
(* the stop leaves the root row after ONE visit more than the last turn *)
Definition pinchStop (n0:nat) (Q:Z) : bool := let k:=level (S n0) in
 if lin3xm8_reg.twoLeanT k Q then true else if lin3xp0_reg.threeWideT k Q then true else
 if lin3xp1_reg.mod8T k &&& lin3xp1_reg.oneAnyT k Q then true else if lin3xi9_reg.shortS k Q then true else lin3xg0_reg.gapT4 k Q &&& lin3y04_switch.leftT (S (S n0)) Q.
Definition foldStop (n0:nat) (Q:Z) : bool := let k:=level (S n0) in
 if stopT k ThreeLean Q then true else if lin3xp0_reg.threeWideT k Q then true else if lin3xi9_reg.shortS k Q then true else if lin3xd9_reg.mergeT k Q then true else lin3xe0_reg.lateT k Q.
Definition goneStop (n0:nat) (s:stopKind) (Q:Z) : bool := let k:=level (S n0) in (if m2 k then true else m3 k) &&& stopT k s Q &&& lin3xf5_kid.overT k Q.
Definition oneStop (n0:nat) (s:stopKind) (Q:Z) : bool := let k:=level (S n0) in
 if bandK s then goneStop n0 s Q else if lin3ex4_pass.stopR k s &&& stopT k s Q then true else if m2 k then pinchStop n0 Q else m3 k &&& foldStop n0 Q.
(* after TWO visits more: the wide band with marker 0 still there *)
Definition twoStop (n0:nat) (s:stopKind) (Q:Z) : bool := let k:=level (S n0) in
 bandK s &&& (if m2 k then true else m3 k) &&& stopT k s Q &&& lin3y03_gap.liftT k Q.
Definition secT (k:nat) (X F U:Z) (kd:secKind) : bool := match kd with
 | SPaid => bigT k U &&& cutE (direct k X 0) U (F+1)%Z X
 | SOdd => if oddF k X F U then true else lin3xe6_odd.oddAF k X F U
 | SEven => lin3w54_wfast.evenRowE k (direct k X 0) U (F+1)%Z X
 | STight => (2*(8*Z.of_nat k+64)<=?U)%Z &&& paidF k X F U
 | SZero => false end.
Definition tailT (k z:nat) (X U2:Z) (f2:lin3f27_link.front) (rows:list (Z*rkind)) : bool := match rows with nil => false | (U3,k3)::us =>
 let M4:=((U3-9)/4)%Z in let vs:=lin3xe2_reg.fill (S z) M4 us in let M3:=((U2-9)/4)%Z in let f3:=nextF f2 U3 M3 k3 in let tb:=table k X (3+z) in
 (9<=?U2)%Z &&& thirdT k X U3 M3 k3 (getE k X tb 1) &&& lin3xe2_reg.endT f3 (upF f3 M4 vs) &&& upT k X (getE k X tb) 0 M4 vs end.
Definition zeroT2 (k z:nat) (X F U2:Z) (rows:list (Z*rkind)) : bool := let l:=List.map fst rows in let U3:=List.nth 0 l 0%Z in let U4:=List.nth 1 l 0%Z in
 let us:=List.skipn 2 l++tiesFrom (z-length (List.skipn 2 l)) (List.last l 0%Z) in
 frontT U4 us z &&& lin3xi2_num.zeroRowT k U2 (F+1)%Z X &&& lin3xi2_face.threeOK k U2 X &&& restF k z X U2 U3 U4 us.
(* an occupied root: first argument = one visit *)
Definition occOne (one:bool) (k:nat) (X:Z) (r:rootKind) (C F U:Z) (kd:secKind) : bool :=
 secT k X F U kd &&& (if rootT k r C then (match r with Low | High => true | _ => false end) else one &&& (match r with High => true | _ => false end) &&& lin3xh1_reg.rootW k C).
Definition occThree (k:nat) (X:Z) (r:rootKind) (C F U:Z) (kd:secKind) : bool :=
 (C mod 4=?3)%Z &&& (match kd with SPaid => true | _ => false end) &&& (match r with Low | Mid | High => true | _ => false end) &&& rootT k r C &&& secT k X F U SPaid &&&
  (if cutE (direct k X 0) U (F+2)%Z X then true else lin3xp7_gone.goneTwoT k (F+1)%Z X).
Definition occT (one:bool) (k:nat) (X:Z) (r:rootKind) (C F U:Z) (kd:secKind) : bool := if (C mod 4=?1)%Z then occOne one k X r C F U kd else occThree k X r C F U kd.
Definition headT (one:bool) (k:nat) (X:Z) (r:rootKind) (C F U:Z) (kd:secKind) : bool := if plainR r then rootT k r C &&& secT k X F U kd else occT one k X r C F U kd.
Definition zeroPart (k z:nat) (X F:Z) (t:ProdLevel) : bool := plainR (pR t) &&& rootT k (pR t) (pC t) &&& zeroT2 k z X F (fst (pTwo t)) (pRows t).
Definition partsT (n0 z:nat) (one:bool) (t:ProdLevel) : bool := let k:=level (S n0) in let X:=scaleT k in let F:=((pC t-12)/4)%Z in let U2:=fst (pTwo t) in let kd:=snd (pTwo t) in
 match kd with SZero => zeroPart k z X F t | _ => headT one k X (pR t) (pC t) F U2 kd &&& tailT k z X U2 (secF U2 kd) (pRows t) end.
Definition numT (k z:nat) (t:ProdLevel) : bool :=
 Nat.eqb k (z+7) &&& Nat.leb 1 z &&& (Z.of_nat z+16<=?1000000)%Z &&& (2*(8*Z.of_nat k+64)<=?pC t)%Z &&& (pC t+3<=?pQ t)%Z.
Definition prodLevelT (n0 z:nat) (t:ProdLevel) : bool := numT (level (S n0)) z t &&&
 let one:=oneStop n0 (pS t) (pQ t) in (if one then true else twoStop n0 (pS t) (pQ t)) &&& partsT n0 z one t.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation upperP := lin3e223_place.upperP.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Notation RootLaw := lin3xs4_parts.RootLaw.
Local Notation RootLawB := lin3xs4_roots.RootLawB.
Local Notation RootOK := lin3xs4_product.RootOK.
Local Notation SecondLaw := lin3xs4_parts.SecondLaw.
Local Notation SecondOK := lin3xs4_parts.SecondOK.
Local Notation TailLaw := lin3xs4_parts.TailLaw.
Local Notation RestOK := lin3xs4_parts.RestOK.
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
Lemma band_ok s : bandK s=true -> stopP k s -> lin3w41_band.liftFour k q.
Proof. intros B SP. destruct s;try discriminate B;cbn [stopP] in SP;cbv zeta in SP;[exact (lin3w41_band.lift_wide _ _ SP)|exact SP]. Qed.
Lemma of_pass s : (exists M fr qe h,lin3xs4_stop.onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h) -> s=true -> StopOK n z (S q).
Proof. intros (M & fr & qe & h & A & B) _. exact (lin3xs4_more.ok_one n z M fr qe h A B). Qed.
Theorem one_stop s Q : oneStop n0 s Q=true -> Z.of_nat q=Q /\ (C<q -> 2*(8*k+64)<=C -> StopOK n z (S q)).
Proof.
 intro H. pose proof k7 as K. unfold oneStop,goneStop,pinchStop,foldStop in H. cbv zeta in H. destruct (bandK s) eqn:B.
 - apply both in H. destruct H as (H & Ov). apply both in H. destruct H as (Rt & St). destruct (stop_ok k s Q K St) as (VQ & SP). split;[exact VQ|]. intros Cq Big.
   apply (lin3xs4_more.ok_gone n0 z Kz Z1 P64 (route_ok n0 Rt) (band_ok s B SP) Cq Big). exact (lin3xf5_kid.over_ok k Q K P64 ltac:(clear - VQ Cq;lia) VQ Ov).
 - destruct (lin3ex4_pass.stopR k s &&& stopT k s Q) eqn:E1.
   { apply both in E1. destruct E1 as (R & St). destruct (stop_ok k s Q K St) as (VQ & SP). split;[exact VQ|]. intros _ _. exact (lin3xs4_more.ok_old n0 z s Kz Z1 P64 R SP). }
   clear E1. destruct (m2 k) eqn:M2.
   + pose proof (proj1 (Nat.eqb_eq _ _) M2) as Mk.
     destruct (lin3xm8_reg.twoLeanT k Q) eqn:E2.
     { destruct (lin3xm8_reg.two_lean_ok k Q K E2) as (VQ & Tw). split;[exact VQ|]. intros _ _. exact (of_pass _ (lin3xs4_more.two_lean_stop n0 z Kz Z1 P64 Mk Tw) eq_refl). }
     destruct (lin3xp0_reg.threeWideT k Q) eqn:E3.
     { destruct (lin3xp0_reg.three_wide_ok k Q K E3) as (VQ & Tw). split;[exact VQ|]. intros _ _. exact (of_pass _ (lin3xs4_more.strip_stop n0 z Kz Z1 Mk Tw) eq_refl). }
     destruct (lin3xp1_reg.mod8T k &&& lin3xp1_reg.oneAnyT k Q) eqn:E4.
     { apply both in E4. destruct E4 as (M8 & E4). destruct (lin3xp1_reg.one_any_ok k Q K E4) as (VQ & Tw). destruct (lin3xp1_reg.mod8_ok _ M8) as (M8' & _). split;[exact VQ|]. intros _ _.
       exact (of_pass _ (lin3xs4_more.one_any_stop n0 z Kz Z1 P64 Mk (lin3xp1_stop.turns_even n M8' K) Tw) eq_refl). }
     destruct (lin3xi9_reg.shortS k Q) eqn:E5.
     { destruct (lin3xi9_reg.short_ok k Q K E5) as (VQ & Bd). split;[exact VQ|]. intros _ _. refine (of_pass _ _ eq_refl). do 4 eexists. exact (lin3xs4_more.pinch_short_pass n0 z Kz Z1 Mk Bd). }
     apply both in H. destruct H as (Gp & Lf).
     destruct (lin3xg0_reg.gap_ok k Q K Gp) as (G & Qv). destruct (lin3xg0_rest.gap_facts n _ K G) as (Lt & S0 & Bd & Co).
     assert (VQ:Z.of_nat q=Q) by (rewrite Lt;exact Qv). rewrite <-Lt in S0,Bd,Co. split;[exact VQ|]. intros _ _.
     exact (of_pass _ (lin3xs4_more.switch_pass n0 z Kz Z1 P64 Mk S0 Bd Co (lin3y04_switch.left_ok _ _ _ VQ Lf)) eq_refl).
   + apply both in H. destruct H as (M3 & H). pose proof (proj1 (Nat.eqb_eq _ _) M3) as Mk.
     destruct (stopT k ThreeLean Q) eqn:E2.
     { destruct (stop_ok k ThreeLean Q K E2) as (VQ & SP). split;[exact VQ|]. intros _ _. exact (of_pass _ (lin3xs4_more.lean_stop_pass n0 z Kz Z1 Mk SP) eq_refl). }
     destruct (lin3xp0_reg.threeWideT k Q) eqn:E3.
     { destruct (lin3xp0_reg.three_wide_ok k Q K E3) as (VQ & Tw). split;[exact VQ|]. intros _ _. exact (of_pass _ (lin3xs4_more.fold_strip_stop n0 z Kz Z1 Mk Tw) eq_refl). }
     destruct (lin3xi9_reg.shortS k Q) eqn:E5.
     { destruct (lin3xi9_reg.short_ok k Q K E5) as (VQ & Bd). split;[exact VQ|]. intros _ _. refine (of_pass _ _ eq_refl). do 4 eexists. exact (lin3xs4_more.fold_short_pass n0 z Kz Z1 Mk Bd). }
     destruct (lin3xd9_reg.mergeT k Q) eqn:E4.
     { destruct (lin3xd9_reg.mergeT_ok k Q K E4) as (VQ & S0 & Bd). split;[exact VQ|]. intros _ _. exact (of_pass _ (lin3xs4_more.merged_stop_pass n0 z Kz Z1 Mk S0 Bd) eq_refl). }
     destruct (lin3xe0_reg.lateT_ok k Q K H) as (VQ & S0 & Bd). split;[exact VQ|]. intros _ _. exact (of_pass _ (lin3xs4_more.late_stop_pass n0 z Kz Z1 Mk P64 S0 Bd) eq_refl).
Qed.
Theorem two_stop s Q : twoStop n0 s Q=true -> Z.of_nat q=Q /\ (C<q -> StopOK n z (S (S q)) /\ 0<mark k).
Proof.
 intro H. pose proof k7 as K. unfold twoStop in H. cbv zeta in H. apply both in H. destruct H as (H & Lt). apply both in H. destruct H as (H & St). apply both in H. destruct H as (B & Rt).
 destruct (stop_ok k s Q K St) as (VQ & SP). split;[exact VQ|]. intro Cq. pose proof (lin3y03_gap.lift_ok k Q K P64 VQ Lt) as Pos.
 split;[|exact Pos]. exact (lin3xs4_more.ok_lift n0 z Kz Z1 (route_ok n0 Rt) (band_ok s B SP) Cq Pos).
Qed.
Hypothesis Zb : (Z.of_nat z+16<=1000000)%Z.
Hypothesis Big : 2*(8*k+64)<=C.
Lemma front_of (v:lin3e257_budget.fields) (A:exists f,lin3i42_link.botG (lin3f27_link.FE,3) v=(f,3)) : exists f,lin3i42_link.botG (lin3f27_link.FE,3) v=(f,3). Proof. exact A. Qed.
(* roots with an entry over any second row *)
Theorem plain_root r Cz : plainR r=true -> rootT k r Cz=true ->
 exists R,RootLaw n0 C R /\ RootLawB n0 R /\ forall mm,lin3xs4_parts.Vis n0 mm -> RootOK n0 mm R.
Proof.
 intros Pl Ro. pose proof k7 as K. destruct (root_ok k r Cz K Ro) as (_ & _ & RP).
 destruct (lin3w48_c_w18_pinch.root_front k C K (lin3e671_law.root_date k K) ltac:(clear - Big;lia)) as (f & Fr).
 destruct r;try discriminate Pl;cbn [rootP] in RP;cbv zeta in RP.
 - exists (lin3xs4_roots.firstR n0 f). destruct (lin3xs4_roots.first_law n0 z Kz f RP) as (A & B). split;[exact A|]. split;[exact B|]. intros mm V. exact (lin3xs4_roots.first_root n0 z Kz P64 Big f mm RP Fr V).
 - exists (lin3xs4_roots.firstR n0 f). destruct (lin3xs4_roots.first_law n0 z Kz f RP) as (A & B). split;[exact A|]. split;[exact B|]. intros mm V. exact (lin3xs4_roots.first_root n0 z Kz P64 Big f mm RP Fr V).
 - destruct RP as (NF & Fu). exists (lin3xs4_roots.extraR n0 f). destruct (lin3xs4_roots.extra_law n0 z Kz f NF Fu) as (A & B). split;[exact A|]. split;[exact B|]. intros mm V. exact (lin3xs4_roots.extra_root n0 z Kz P64 Big f mm NF Fu Fr V).
 - destruct (lin3ex4_root.void_front n0 z Kz Big RP) as (g & Fg). exists (lin3xs4_roots.voidR n0 g). destruct (lin3xs4_roots.void_law n0 z Kz g RP) as (A & B). split;[exact A|]. split;[exact B|]. intros mm V. exact (lin3xs4_roots.void_root n0 z Kz P64 Big g mm RP Fg V).
Qed.
Lemma odd_of a : C mod 4=a -> a=1 \/ a=3 -> C mod 2=1.
Proof. intros M A. pose proof (Nat.div_mod_eq C 4). pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). clear - M A H H0 H1. lia. Qed.
(* occupied roots, contact at most 4 of 4^P: any visit count *)
Lemma occ_any f : lin3w43_face.enterOcc n -> C mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z -> lin3xs4_roots.occFront n0 f ->
 exists R,RootLaw n0 (S C) R /\ lin3xs4_product.rF R=f /\ forall mm,lin3xs4_parts.Vis n0 mm -> RootOK n0 mm R.
Proof.
 intros En Od XA X4 Ff. exists (lin3xs4_roots.occR n0 f). split;[exact (lin3xs4_roots.occ_law n0 f En)|]. split;[reflexivity|]. intros mm V.
 apply (lin3xs4_roots.occ_root n0 z Kz P64 Big f mm Od XA);[clear - X4;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia) ltac:(lia));lia|exact Ff|].
 destruct V as [E|(E & Pos)];[left;exact E|right;exact (conj E (conj Pos X4))].
Qed.
Theorem occ_one_root r Cz : (match r with Low | High => true | _ => false end)=true -> rootT k r Cz=true -> C mod 4=1 ->
 exists R,RootLaw n0 (S C) R /\ lin3xs4_product.rF R=F1 /\ forall mm,lin3xs4_parts.Vis n0 mm -> RootOK n0 mm R.
Proof.
 intros Pl Ro M. pose proof k7 as K. destruct (root_ok k r Cz K Ro) as (_ & _ & RP). pose proof (odd_of 1 M (or_introl eq_refl)) as Od.
 destruct r;try discriminate Pl;cbn [rootP] in RP;cbv zeta in RP.
 - destruct (lin3x05_case.case_one k K M RP) as (Cs & X4).
   exact (occ_any F1 (fun U c=>lin3x05_site.occ_site n U c K Cs) Od (lin3x05_guard.case_cap k K Cs) X4 (or_introl (conj M eq_refl))).
 - destruct (lin3w48_c_w43_level.high_facts k K M RP) as (Pr & XA & X4).
   exact (occ_any F1 (lin3w43_face.enter_high n K M Pr) Od XA X4 (or_introl (conj M eq_refl))).
Qed.
Theorem occ_wide_root Cz : lin3xh1_reg.rootW k Cz=true -> C mod 4=1 ->
 exists R,RootLaw n0 (S C) R /\ lin3xs4_product.rF R=F1 /\ RootOK n0 (S q) R.
Proof.
 intros Ro M. pose proof k7 as K. destruct (lin3xh1_reg.rootW_ok k Cz K Ro) as (_ & _ & W). destruct (lin3xh1_root.facts_w k K M W) as (Pr & XA & X5).
 exists (lin3xs4_roots.occR n0 F1). split;[exact (lin3xs4_roots.occ_law n0 F1 (lin3w43_face.enter_high n K M Pr))|]. split;[reflexivity|].
 exact (lin3xs4_roots.occ_root n0 z Kz P64 Big F1 (S q) (odd_of 1 M (or_introl eq_refl)) XA X5 (or_introl (conj M eq_refl)) (or_introl eq_refl)).
Qed.
Theorem occ_three_root r Cz : (match r with Low | Mid | High => true | _ => false end)=true -> rootT k r Cz=true -> C mod 4=3 -> lin3e786_switch.secondToll k=true ->
 exists R,RootLaw n0 (S C) R /\ lin3xs4_product.rF R=lin3f27_link.FE /\ forall mm,lin3xs4_parts.Vis n0 mm -> RootOK n0 mm R.
Proof.
 intros Pl Ro M Tl. pose proof k7 as K. destruct (root_ok k r Cz K Ro) as (_ & _ & RP). pose proof (odd_of 3 M (or_intror eq_refl)) as Od.
 pose proof (lin3w23_marker.last_marker k K P64) as Mq.
 assert (O:lin3x05_cross.occRoot k).
 { destruct r;try discriminate Pl;cbn [rootP] in RP;cbv zeta in RP.
   - exact (lin3x05_shape.occ_root_low n z Kz M RP Tl Mq). - exact (lin3x05_shape.occ_root_middle n z Kz M RP Tl Mq). - exact (lin3xo5_root.occ_root_high n z Kz M RP Tl Mq). }
 destruct O as (Cs & X4 & _).
 exact (occ_any lin3f27_link.FE (fun U c=>lin3x05_site.occ_site n U c K Cs) Od (lin3x05_guard.case_cap k K Cs) X4 (or_intror (conj M eq_refl))).
Qed.
(* second rows *)
Theorem sec_ok F U kd : Z.of_nat (finalK k)=F -> secT k X F U kd=true ->
 Z.of_nat (horizonX k)=U /\ exists w2,SecondLaw n0 C w2 /\ forall f,SecondOK n0 z f w2 (secF U kd).
Proof.
 intros EF T. pose proof k7 as K. pose proof (scale_ok k) as EX.
 assert (S2:forall f2 w2,lin3xe2_num.secondIs k U f2 w2 -> Z.of_nat (horizonX k)=U /\ exists w2,SecondLaw n0 C w2 /\ forall f,SecondOK n0 z f w2 f2).
 { intros f2 w2 W. split;[exact (proj1 W)|]. exists w2. split;[exact (lin3xs4_rows.second_law n0 z Kz U f2 w2 W)|]. intro f. exact (lin3xs4_rows.second_ok n0 z f U f2 w2 W). }
 destruct kd;cbn [secT secF] in T|-*;[| | | |discriminate T].
 - apply both in T. destruct T as (B & T). rewrite cut_e in T. exact (S2 _ _ (second_paid k X F U K EX EF B T)).
 - destruct (oddF k X F U) eqn:O.
   + rewrite odd_eq in O. exact (S2 _ _ (second_unpaid k U _ (lin3xd7_root.low_odd k X F U K EX EF O))).
   + rewrite lin3xe6_odd.oddA_eq in T. exact (S2 _ _ (second_unpaid k U _ (lin3xe6_odd.low_oddA k X F U K EX EF T))).
 - rewrite lin3w54_wfast.evenRow_e in T. exact (S2 _ _ (second_unpaid k U _ (lin3xd7_root.low_even2 k X F U K EX EF T))).
 - apply both in T. destruct T as (B2 & T). apply Z.leb_le in B2. rewrite paid_eq in T.
   destruct (lin3w48_c_w24_two.paid_facts k X F U K EX EF T) as (V2 & Tl & Ok & J5 & Ends). split;[exact V2|].
   eexists. split;[exact (lin3xs4_rows.second_law_tight n0 z Kz Ok Tl)|]. intro f. exact (lin3xs4_rows.second_ok_tight n0 z Kz Z1 f U V2 B2 J5 Ends).
Qed.
Theorem sec_three F U : Z.of_nat (finalK k)=F -> C mod 4=3 -> secT k X F U SPaid=true -> (if cutE (direct k X 0) U (F+2)%Z X then true else lin3xp7_gone.goneTwoT k (F+1)%Z X)=true ->
 Z.of_nat (horizonX k)=U /\ lin3e786_switch.secondToll k=true /\ SecondLaw n0 (S C) (lin3x05_pass.secondOcc k) /\ SecondOK n0 z lin3f27_link.FE (lin3x05_pass.secondOcc k) (secF U SPaid).
Proof.
 intros EF M T G. pose proof k7 as K. pose proof (scale_ok k) as EX. cbn [secT] in T. apply both in T. destruct T as (B & T). rewrite cut_e in T.
 pose proof (second_paid k X F U K EX EF B T) as W. destruct W as (V2 & S2 & _ & _ & _ & W).
 assert (Tl:lin3e786_switch.secondToll k=true).
 { destruct (lin3w48_c_w12_level.cut_facts k 0 (Z.to_nat U) (S (finalK k)) U (F+1)%Z X K EX ltac:(clear - V2;lia) ltac:(clear - EF;lia) T) as (h & Eh & S0 & H1 & _).
   exact (proj1 (proj2 (proj2 (lin3w11_rows.second_cut k h K S0 H1)))). }
 split;[exact V2|]. split;[exact Tl|]. split;[exact (lin3xs4_rows.second_law_three n0 z Kz Z1 S2 Tl)|].
 destruct (cutE (direct k X 0) U (F+2)%Z X) eqn:E.
 - rewrite cut_e in E. exact (lin3xs4_rows.second_ok_three n0 z Kz Z1 lin3f27_link.FE X F U (c12 n0 Big) M EX EF V2 E B).
 - exact (lin3xs4_rows.second_ok_gone n0 z Kz Z1 lin3f27_link.FE X F U ltac:(discriminate) (c12 n0 Big) M EX EF T B V2 G).
Qed.
(* the rows from three up *)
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
 refine (lin3xs4_tails.rest_ok n0 z Kz f2 _ O (lin3xs4_tails.rows_tail n0 z Kz (f2,3) _ _ (Fr3 f2) Ru) _).
 intro g. exact (lin3xe2_reg.end_ok _ _ g Te).
Qed.
End Level.
Theorem prod_step n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> prodLevelT n0 z t=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold prodLevelT,numT,partsT,zeroPart,headT in H. cbv zeta in H. set (k:=level (S n0)) in *.
 apply both in H. destruct H as (H & Pt). apply both in Pt. destruct Pt as (St & Pt). do 4 (apply both in H;let A:=fresh "A" in destruct H as (H & A)).
 apply Nat.eqb_eq in H. rename H into Kz. apply Nat.leb_le in A2. apply Z.leb_le in A,A0,A1. rename A2 into Z1.
 assert (K:7<=k) by (clear - Kz;lia).
 assert (Dt:exists r,rootT k r (pC t)=true \/ lin3xh1_reg.rootW k (pC t)=true).
 { destruct (snd (pTwo t)) eqn:Kd;
   try (apply both in Pt;destruct Pt as (Pt & _);destruct (plainR (pR t));[apply both in Pt;destruct Pt as (Pt & _);exists (pR t);left;exact Pt|];
     unfold occT,occOne,occThree in Pt;destruct (pC t mod 4=?1)%Z;[apply both in Pt;destruct Pt as (_ & Pt);destruct (rootT k (pR t) (pC t)) eqn:Rt;[exists (pR t);left;exact Rt|apply both in Pt;destruct Pt as (_ & Pt);exists High;right;exact Pt]
      |do 2 (apply both in Pt;destruct Pt as (Pt & _));apply both in Pt;destruct Pt as (_ & Pt);exists (pR t);left;exact Pt]).
   apply both in Pt. destruct Pt as (Pt & _). apply both in Pt. destruct Pt as (_ & Pt). exists (pR t). left. exact Pt. }
 assert (VP:Z.of_nat (rootDate k)=pC t /\ (64<=lin3e83_law.pK k)%Z).
 { destruct Dt as (r & [D|D]);[destruct (root_ok k r _ K D) as (V & P & _)|destruct (lin3xh1_reg.rootW_ok k _ K D) as (V & P & _)];exact (conj V P). }
 clear Dt. destruct VP as (V & P64). assert (Big:2*(8*k+64)<=rootDate k) by (clear - V A0;lia).
 pose proof (scale_ok k) as EX. pose proof (final_ok k (pC t) ltac:(clear - A0;lia) V) as EF.
 (* the stop *)
 assert (Sp:exists mm,StopOK (S n0) z mm /\ lin3xs4_parts.Vis n0 mm /\ (oneStop n0 (pS t) (pQ t)=true -> mm=S (lastTurn k))).
 { destruct (oneStop n0 (pS t) (pQ t)) eqn:O.
   - destruct (one_stop n0 z Kz Z1 P64 _ _ O) as (VQ & Sk). exists (S (lastTurn k)). split;[apply Sk;[fold k in VQ;fold k;clear - V VQ A;lia|exact Big]|]. split;[left;reflexivity|reflexivity].
   - destruct (two_stop n0 z Kz Z1 P64 _ _ St) as (VQ & Sk). destruct (Sk ltac:(fold k in VQ;fold k;clear - V VQ A;lia)) as (Sk1 & Pos).
     exists (S (S (lastTurn k))). split;[exact Sk1|]. split;[right;exact (conj eq_refl Pos)|discriminate]. }
 destruct Sp as (mm & Sk & Vi & Vo).
 pose proof (cap_ok z A1) as Zb.
 destruct (snd (pTwo t)) eqn:Kd.
 5:{ apply both in Pt. destruct Pt as (Pt & Rw). apply both in Pt. destruct Pt as (Pl & Ro).
   destruct (plain_root n0 z Kz P64 Big _ _ Pl Ro) as (R & _ & Lb & Rk).
   unfold zeroT2 in Rw. cbv zeta in Rw. do 3 (apply both in Rw;let A:=fresh "R" in destruct Rw as (Rw & A)). apply front_ok in Rw. rewrite rest_eq in R0.
   destruct (lin3xi2_num.zero_facts k _ _ _ K EX EF R2) as (E2 & Zt & _ & Ch).
   pose proof (proj2 (lin3e786_test.second_train k K) Ch) as Tp.
   exact (lin3xs4_product.product_level n0 z mm R _ Kz Sk (Rk mm Vi) (lin3xs4_tails.zero_entry n0 z Kz R _ _ _ _ _ EX E2 Zt Tp R0 Z1 Zb Lb)
     (lin3xs4_tails.zero_rows n0 z Kz (lin3xs4_product.rF R) _ _ _ _ _ EX E2 Zt R0 Z1 R1 Rw) src Start Nx). }
 all:apply both in Pt;destruct Pt as (Pt & Tl);destruct (plainR (pR t)) eqn:Pl;
  [apply both in Pt;destruct Pt as (Ro & Se);destruct (plain_root n0 z Kz P64 Big _ _ Pl Ro) as (R & La & _ & Rk);
   destruct (sec_ok n0 z Kz Z1 _ _ _ EF Se) as (E2 & w2 & S2 & So);destruct (tail_ok n0 z Kz A1 _ _ _ E2 Tl) as (T1 & T2);
   exact (lin3xs4_parts.parts_level n0 z Kz Z1 Zb mm R _ w2 _ _ Sk (Rk mm) La S2 (So _) T1 T2 src Start Nx)|].
 all:unfold occT,occOne,occThree in Pt;destruct (pC t mod 4=?1)%Z eqn:M1;
  [pose proof (mod_nat k (pC t) 1 V M1) as M;apply both in Pt;destruct Pt as (Se & Ro);destruct (sec_ok n0 z Kz Z1 _ _ _ EF Se) as (E2 & w2 & S2 & So);destruct (tail_ok n0 z Kz A1 _ _ _ E2 Tl) as (T1 & T2);
   pose proof (lin3xs4_rows.second_law_one n0 w2 (c12 n0 Big) ltac:(fold k;rewrite M;discriminate) S2) as S3;
   destruct (rootT k (pR t) (pC t)) eqn:Rt;
   [destruct (occ_one_root n0 z Kz Z1 P64 Big _ _ Ro Rt M) as (R & La & Ef & Rk);
    exact (lin3xs4_parts.parts_level n0 z Kz Z1 Zb mm R _ w2 _ _ Sk (Rk mm) La S3 (So _) T1 T2 src Start Nx)
   |apply both in Ro;destruct Ro as (Ro & Rw);apply both in Ro;destruct Ro as (On & _);rewrite (Vo On) in Sk;
    destruct (occ_wide_root n0 z Kz Z1 P64 Big _ Rw M) as (R & La & Ef & Rk);
    exact (lin3xs4_parts.parts_level n0 z Kz Z1 Zb _ R _ w2 _ _ Sk (fun _=>Rk) La S3 (So _) T1 T2 src Start Nx)]|].
 all:do 5 (apply both in Pt;let A:=fresh "B" in destruct Pt as (Pt & A));try discriminate B3.
 pose proof (mod_nat k (pC t) 3 V Pt) as M.
 destruct (sec_three n0 z Kz Z1 Big _ _ EF M B0 B) as (E2 & Tw & S2 & So). destruct (tail_ok n0 z Kz A1 _ _ _ E2 Tl) as (T1 & T2).
 destruct (occ_three_root n0 z Kz Z1 P64 Big _ _ B2 B1 M Tw) as (R & La & Ef & Rk).
 rewrite <-Ef in So.
 exact (lin3xs4_parts.parts_level n0 z Kz Z1 Zb mm R _ _ _ _ Sk (Rk mm) La S2 So T1 T2 src Start Nx).
Qed.

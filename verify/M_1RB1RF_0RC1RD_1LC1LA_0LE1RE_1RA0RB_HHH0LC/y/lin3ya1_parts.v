(* lin3ya1_parts (stage lin3ya1, by hand): THE LEVEL STEP FROM PART STATEMENTS, over the base of lin3ya0.  Propositions only: no boolean test, no table, no level cap, no number width.
   Pinch and fold, n = S n0, k = level n = z+7, C = rootDate k:
     stop   stopC n0 z       some stop leaves the root row (visit count mm = last turn + 1, or + 2 with marker 0 still there)
     root   rootC Cr f mm    a root part (lin3xt2_prod.rootG: any bottom under the row) that is walked at visit count mm, ends with front f and reads row two at date Cr;  rootB mm: a root of the old form over ANY base, for a row two that carries
     rows   rowsC Cr f       row two, tail and row links from front f at date Cr;                                            rowsB: rows whose arrival fits any such base
   The coordinates talk to each other through ONE value only, the root class: plain (date C, any front, any base), odd1 (date C+1, front F1), odd3 (date C+1, front FE).
   Line, N = k-4: LineStop N e and RestAt N e of lin3ya3_line, the same e.   Child: any stop predicate S hh cb and a rest that takes every stop of S; the instance over StopM is lin3ya4's.
   Proves no level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From L3 Require lin3v13_scan lin3xs6_z_v13_scan lin3w03_size lin3xs6_z_w11_size lin3x05_shape lin3xv1_date lin3xv1_margin lin3e707_token lin3xs4_product lin3xs4_parts lin3xs4_roots lin3ya3_z_xs4_product lin3ya3_z_xs4_parts lin3ya3_z_xs4_stop lin3xt2_prod lin3ya8_z_xt2_prod lin3ya3_line lin3f27_link lin3f27_fold lin3e659_bound lin3e257_measured lin3e504_hist lin3e671_law lin3e699_guard lin3e83_law lin3e223_place lin3e41_tow lin3e20_zone lin3i08_join lin3w48_c_w29_pinch.
From L3 Require Import lin3r_rules lin3e221_loop lin3ex1_levels lin3ya0_free lin3ya1_cond.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Local Notation Vis := lin3ya3_z_xs4_parts.Vis.
Local Notation RootOK := lin3ya3_z_xs4_product.RootOK.
Local Notation RootLaw := lin3ya3_z_xs4_parts.RootLaw.
Local Notation RootLawB := lin3xs4_roots.RootLawB.
Local Notation WalkG := lin3ya8_z_xt2_prod.WalkG.
Local Notation RootLawG := lin3ya8_z_xt2_prod.RootLawG.
Local Notation gF := lin3xt2_prod.gF.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Definition stopC (n0 z:nat) : Prop := exists mm,StopOK (S n0) z mm.
Definition rootC (n0 z Cr:nat) (f:lin3f27_link.front) (mm:nat) : Prop := exists R,gF R=f /\ RootLawG n0 Cr R /\ (StopOK (S n0) z mm -> WalkG n0 mm R).
Definition rowsC (n0 z Cr:nat) (f:lin3f27_link.front) : Prop := exists w2 f2 tl,lin3ya3_z_xs4_parts.SecondLaw n0 Cr w2 /\ lin3ya3_z_xs4_parts.SecondOK n0 z f w2 f2 /\ lin3ya3_z_xs4_parts.TailLaw n0 z tl /\ lin3ya3_z_xs4_parts.RestOK n0 z f2 tl.
Definition rootB (n0 mm:nat) : Prop := exists R,RootLawB n0 R /\ RootOK n0 mm R.
Definition rowsB (n0 z:nat) : Prop := exists ws,(forall R,RootLawB n0 R -> lin3ya3_z_xs4_product.EntryOK n0 z R ws) /\ forall f,lin3ya3_z_xs4_product.RowsOK n0 z f ws.
Definition regGood (n0 z:nat) : Prop := exists mm,StopOK (S n0) z mm /\ Vis n0 mm /\ ((exists Cr f,rootC n0 z Cr f mm /\ rowsC n0 z Cr f) \/ (rootB n0 mm /\ rowsB n0 z)).
Lemma stop_vis n0 z mm : StopOK (S n0) z mm -> Vis n0 mm.
Proof. intros (M & fr & qe & h & [(-> & _)|(-> & J & _)] & _);[left;reflexivity|right;exact (conj eq_refl J)]. Qed.
Theorem reg_parts_step n0 z : level (S n0)=z+7 -> 1<=z -> regGood n0 z -> regStep n0 z.
Proof.
 intros Kz Z1 (mm & St & Vi & [(Cr & f & (R & <- & Rl & Wk) & (w2 & f2 & tl & Sl & So & Tl & Ro))|((R & Rl & Rk) & (ws & En & Rw))]) src Start Nx.
 - exact (lin3ya8_z_xt2_prod.parts_levelG n0 z mm R Cr w2 f2 tl Kz Z1 (Z.le_refl _) St (fun _=>Wk St) Rl Sl So Tl Ro src Start Nx).
 - exact (lin3ya3_z_xs4_product.product_level n0 z mm R ws Kz St Rk (En R Rl) (Rw _) src Start Nx).
Qed.
Theorem reg_parts_stepAt k : 9<=k -> k mod 4=2 \/ k mod 4=3 -> regGood (k-5) (k-7) -> stepAt k.
Proof. intros K M H. apply (reg_stepAt k K M). apply reg_parts_step;[unfold level;clear - K;lia|clear - K;lia|exact H]. Qed.
(* every root part of the old form (lin3xs4_product.rootD, with RootLaw and RootOK) is one of rootC: the scan guard comes from the size of the stop *)
Theorem old_walk n0 z mm R : level (S n0)=z+7 -> StopOK (S n0) z mm -> RootOK n0 mm R -> WalkG n0 mm (lin3ya8_z_xt2_prod.ofOld n0 R).
Proof.
 intros Kz St Rk. pose proof (stop_vis n0 z mm St) as Vi. destruct St as (M & fr & qe & h & Lv & (Nf & Hh' & (W1 & W2) & _)).
 assert (Mm:S (lastTurn (level (S n0)))<=mm<=S (S (lastTurn (level (S n0))))) by (destruct Vi as [->|(-> & _)];lia).
 apply (lin3ya8_z_xt2_prod.old_root n0 mm R Mm Rk). destruct Rk as ((U0 & Up) & Uq & Hh & Fr & Pay & Gd).
 destruct (lin3xs6_z_w11_size.stop_sizes (S n0) z qe h mm Kz Hh' Mm W1 W2) as (S1 & S3 & S4).
 pose proof (lin3w03_size.limit_up (level (S n0)) z Kz) as Lu. pose proof (lin3w03_size.root_floor (level (S n0)) z) as Rf.
 destruct (Gd FE (lin3e20_zone.Pnx (lin3e223_place.upperP (level (S n0)))+39) 0 ltac:(discriminate) (le_n _)) as (_ & _ & _ & _ & Gv & _);[|exact Gv].
 set (u:=lin3xs4_product.rU R) in *.
 assert (Gn:lin3f27_link.rowGrow (lin3e257_measured.lowD (level (S n0)) 3) (lin3e504_hist.due (level (S n0)) 0) u mm<=lin3f27_link.rowGrow (lin3e257_measured.lowD (level (S n0)) 3) (lin3e504_hist.due (level (S n0)) 0) (rootDate (level (S n0))) mm+1).
 { destruct (Nat.eq_dec u (rootDate (level (S n0)))) as [E|E];[rewrite E;lia|]. replace u with (S (rootDate (level (S n0)))) by lia. replace mm with (S (mm-1)) by lia. apply lin3w48_c_w29_pinch.grow_next. lia. }
 clear - S1 S4 Lu Gn. lia.
Qed.
Theorem old_rootC n0 z mm Cr R : level (S n0)=z+7 -> RootLaw n0 Cr R -> RootOK n0 mm R -> rootC n0 z Cr (lin3xs4_product.rF R) mm.
Proof. intros Kz La Rk. exists (lin3ya8_z_xt2_prod.ofOld n0 R). split;[reflexivity|]. split;[exact La|]. intro St. exact (old_walk n0 z mm R Kz St Rk). Qed.
(* THE COORDINATES.  A root class is good at EVERY visit count the level can have, so it does not mention the stop. *)
Definition rootPlain (n0 z:nat) : Prop := (exists f,forall mm,Vis n0 mm -> rootC n0 z (rootDate (level (S n0))) f mm) /\ forall mm,Vis n0 mm -> rootB n0 mm.
Definition rootOdd1 (n0 z:nat) : Prop := forall mm,Vis n0 mm -> rootC n0 z (S (rootDate (level (S n0)))) F1 mm.
Definition rootOdd3 (n0 z:nat) : Prop := forall mm,Vis n0 mm -> rootC n0 z (S (rootDate (level (S n0)))) FE mm.
Definition rowsPlain (n0 z:nat) : Prop := (forall f,rowsC n0 z (rootDate (level (S n0))) f) \/ rowsB n0 z.
Definition rowsOdd1 (n0 z:nat) : Prop := rowsC n0 z (S (rootDate (level (S n0)))) F1.
Definition rowsOdd3 (n0 z:nat) : Prop := rowsC n0 z (S (rootDate (level (S n0)))) FE.
(* one cover per coordinate, each with its own gap: the only thing the rows are told is the root class *)
Theorem reg_cover n0 z (GS GR GW:Prop) : stopC n0 z \/ GS -> rootPlain n0 z \/ rootOdd1 n0 z \/ rootOdd3 n0 z \/ GR ->
 (rootPlain n0 z -> rowsPlain n0 z \/ GW) -> (rootOdd1 n0 z -> rowsOdd1 n0 z \/ GW) -> (rootOdd3 n0 z -> rowsOdd3 n0 z \/ GW) -> regGood n0 z \/ GS \/ GR \/ GW.
Proof.
 intros [(mm & St)|H] Ro W0 W1 W3;[|tauto]. pose proof (stop_vis n0 z mm St) as Vi.
 destruct Ro as [Ro|[Ro|[Ro|Ro]]];[| | |tauto].
 - destruct (W0 Ro) as [Rw|G];[|tauto]. destruct Ro as ((f & Rc) & Rb). left. exists mm. split;[exact St|]. split;[exact Vi|]. destruct Rw as [Rw|Rw];[left|right;exact (conj (Rb mm Vi) Rw)].
   exists (rootDate (level (S n0))),f. exact (conj (Rc mm Vi) (Rw f)).
 - destruct (W1 Ro) as [Rw|G];[|tauto]. left. exists mm. split;[exact St|]. split;[exact Vi|]. left. do 2 eexists. exact (conj (Ro mm Vi) Rw).
 - destruct (W3 Ro) as [Rw|G];[|tauto]. left. exists mm. split;[exact St|]. split;[exact Vi|]. left. do 2 eexists. exact (conj (Ro mm Vi) Rw).
Qed.
(* THE LINE *)
Definition lineGood (N:nat) : Prop := exists e,lin3ya3_line.LineStop N e /\ lin3ya3_line.RestAt N e.
Theorem line_parts_step N : lineGood N -> lineStep N.
Proof. intros (e & St & Re) src dst0 Start Run En. exact (Re src dst0 Start Run En St). Qed.
Theorem line_cover N (GS GR:Prop) : lin3ya3_line.LineStop N 0 \/ lin3ya3_line.LineStop N 1 \/ GS -> (lin3ya3_line.LineStop N 0 -> lin3ya3_line.RestAt N 0 \/ GR) -> (lin3ya3_line.LineStop N 1 -> lin3ya3_line.RestAt N 1 \/ GR) ->
 lineGood N \/ GS \/ GR.
Proof. intros [S0|[S1|G]] R0 R1;[destruct (R0 S0) as [R|R]|destruct (R1 S1) as [R|R]|];[left;exists 0;exact (conj S0 R)|tauto|left;exists 1;exact (conj S1 R)|tauto|tauto]. Qed.
(* THE CHILD, over any stop predicate *)
Definition kidStopT : Type := nat->nat->nat->Prop.      (* n, hh, cb *)
Definition kidRest (P:kidStopT) (n0 z:nat) : Prop := forall hh cb,P (S n0) hh cb -> kidStep n0 z.
Theorem kid_cover (P:kidStopT) n0 z (GS GR:Prop) : (exists hh cb,P (S n0) hh cb) \/ GS -> kidRest P n0 z \/ GR -> kidStep n0 z \/ GS \/ GR.
Proof. intros [(hh & cb & S)|G] [R|R];[left;exact (R hh cb S)|tauto|tauto|tauto]. Qed.

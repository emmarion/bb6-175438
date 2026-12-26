From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3r_rules.
From L3 Require lin3ex1_levels lin3ex7_exact lin3ex7_c_y03_num lin3ex7_all lin3exd_stop lin3exf_root lin3exf_size lin3exf_stopx lin3exg_class lin3exg_test lin3exr_cond lin3e83_law lin3e699_pin lin3e27_geo lin3e697_power.
Local Open Scope Z_scope.
(* lin3exw_seq (exploration NUMBERS).  THE SEQUENCES BEHIND THE LEVELS, THEIR EXACT RECURSION, AND THE REDUCTION SPLIT INTO COVERAGE AND NUMBERS.
   Proves no level, moves no step bound.
     power_step, y_step     : A(k+1) = 2^11 A(k)^4,  4 Y(k) = Y(k+1) + 3 * 87 * 2^50 * 1479 * 1021^3
     cross_step, root_step  : hence the ratio A/B of the stop and A/X of the root go to their FOURTH POWER times an explicit factor (in logs: phase -> 4 phase + drift)
     level_split            : k >= 7: the stop and the root of level k have a law, or one of the seven explicit intervals is hit (k mod 4 <> 1)
     never_halts_split      : coverage of the cells + a step (or a table) at every level in an interval -> no halt from blank
     never_halts_avoid      : the same with "no level from 287 on is in an interval"; this second hypothesis is COMPUTED TO BE FALSE (first level 315) and stands here only as the exact shape of the number statement
     tables_need_avoid      : if tables of the old exact checker did it all, the number statement would follow (levels 2, 3 mod 4) *)
Notation pK := lin3e83_law.pK.
Notation Yq := lin3e83_law.Yq.
Notation measured := lin3e699_pin.measured.
Notation lam2 := lin3e27_geo.lam2.
Notation XR := lin3exf_root.XR.
Notation paired := lin3e697_power.paired.
Lemma pK_nn k : (1<=k)%nat -> 0<=pK k.
Proof. intro K. pose proof (lin3exd_stop.pK_closed k K). assert (1<=4^Z.of_nat k) by (apply (Z.pow_le_mono_r 4 0);lia). lia. Qed.
Theorem power_step k : (1<=k)%nat -> 2^pK (S k)=2^11*(2^pK k)^4.
Proof.
 intro K. pose proof (pK_nn k K) as P. rewrite (lin3exd_stop.pK_succ k K). rewrite <-Z.pow_mul_r by lia. rewrite <-Z.pow_add_r by lia. f_equal. ring.
Qed.
Theorem y_step k : 4*Yq k 20 5=Yq (S k) 20 5+3*(87*(2^50*(1479*1021^3))).
Proof. rewrite !lin3exd_stop.Yq_closed. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. Qed.
(* t(k) = A(k)/B(k,q): t(k+1) = t(k)^4 * 2^11 lam2^(6-e) Y(k)^4 / Y(k+1) for the turns q and 4q+e *)
Theorem cross_step k q e : (1<=k)%nat ->
 2^pK (S k)*(measured k q)^4*(Yq (S k) 20 5*lam2^Z.of_nat e)=2^11*(2^pK k)^4*(Yq k 20 5)^4*lam2^6*measured (S k) (4*q+e).
Proof.
 intro K. rewrite (power_step k K). unfold lin3e699_pin.measured.
 replace (Z.of_nat (4*q+e+2)) with (4*Z.of_nat q+Z.of_nat e+2) by lia. replace (Z.of_nat (q+2)) with (Z.of_nat q+2) by lia.
 rewrite !Z.pow_add_r by lia. rewrite (Z.mul_comm 4 (Z.of_nat q)),Z.pow_mul_r by lia. ring.
Qed.
Theorem root_step k a e : (1<=k)%nat -> 0<=a -> 0<=e ->
 2^pK (S k)*(XR k a)^4*(Yq (S k) 20 5*paired^e)=2^11*(2^pK k)^4*(Yq k 20 5)^4*XR (S k) (4*a+e).
Proof.
 intros K A E. rewrite (power_step k K). unfold lin3exf_root.XR. rewrite Z.pow_add_r by lia. rewrite (Z.mul_comm 4 a),Z.pow_mul_r by lia. ring.
Qed.

(* the seven intervals (G2 G3 G4 G7 G8 of the stop, E1 O2 of the root).  The formulas are those of the levels k mod 4 <> 1; a line level (k mod 4 = 1) has other constants and is kept apart. *)
Definition hardAt (k:nat) : Prop := (k mod 4<>1)%nat /\ (lin3exf_stopx.gapAtx k \/ lin3exg_class.rootNoLaw k).
Definition lawful (k:nat) : Prop := (exists s,lin3ex7_c_y03_num.stopP k s) /\ exists r,lin3ex7_c_y03_num.rootP k r.
Theorem level_split k : (7<=k)%nat -> (k mod 4=1)%nat \/ lawful k \/ hardAt k.
Proof.
 intro K. destruct (Nat.eq_dec (k mod 4) 1) as [M|M];[left;exact M|right]. unfold lawful,hardAt.
 destruct (lin3exd_stop.window_exists k K) as (Q & L & W).
 destruct (lin3exf_stopx.split_coverx _ _ (lin3exd_stop.meas_pos k _ K) W) as [(s & C)|G];[|right;split;[exact M|left;exists Q;exact (conj L (conj W G))]].
 destruct (lin3exg_class.rwinx_exists k K) as (a & ev & A2 & Wr).
 assert (PA:0<2^pK k) by (apply Z.pow_pos_nonneg;[reflexivity|apply pK_nn;lia]).
 destruct (lin3exg_class.split_coverx ev _ _ PA (lin3exf_root.xr_pos k a K ltac:(lia))) as [(r & R)|G];[|right;split;[exact M|right;exists a,ev;exact (conj A2 (conj Wr G))]].
 left. split.
 - exists s. apply (lin3exf_stopx.stop_cellx 1073741808 eq_refl k s Q K L) in C. exact (proj2 (lin3exf_stopx.stopTx_sound k s Q K C)).
 - exists r. exact (proj2 (lin3exg_class.class_at k a ev K ltac:(lia) Wr r) R).
Qed.
(* COVERAGE: every line level, and every other level whose stop and root have a law, has a table or its own step (this hides the rows, the widths, the caps, the products of laws and the whole line; NOT known) *)
Definition Coverage (K:nat) : Prop := forall k,(K<=k)%nat -> (k mod 4=1)%nat \/ lawful k -> lin3exr_cond.owed k.
(* what remains for the levels in the intervals: a table or an own step *)
Definition HardSteps (K:nat) : Prop := forall k,(K<=k)%nat -> hardAt k -> lin3exr_cond.owed k.
(* the pure number statement: the explicit integers A(k), B(k,q), X(k,a) never fall in the intervals from K on *)
Definition Avoid (K:nat) : Prop := forall k,(K<=k)%nat -> ~hardAt k.
Theorem never_halts_split : Coverage 287 -> HardSteps 287 -> ~halts tm c0.
Proof.
 intros C H. apply lin3exr_cond.never_halts_from287. intros k L. destruct (level_split k ltac:(lia)) as [G|[G|G]];[exact (C k L (or_introl G))|exact (C k L (or_intror G))|exact (H k L G)].
Qed.
Theorem never_halts_avoid : Coverage 287 -> Avoid 287 -> ~halts tm c0.
Proof. intros C A. apply (never_halts_split C). intros k L G. exfalso. exact (A k L G). Qed.
Theorem tables_need_avoid K : (forall k,(K<=k)%nat -> lin3ex7_all.levelX k) -> forall k,(K<=k)%nat -> (k mod 4=2 \/ k mod 4=3)%nat -> ~hardAt k.
Proof. intros H k L M (_ & [G|G]);destruct (lin3exg_test.levelX_nolaw k M (H k L)) as (A & B);[exact (A G)|exact (B G)]. Qed.
(* the part of the stop intervals that NO checker of 2026-12-25 takes on any route (READ from lin3exr/law.py; R = A/(pf B)):
   MergeTwo 5..2401/472, 2400/421..601/103, 20/3..75/11; MergeFour 5..5.1825, 5.2016..5.2288, 5.698..9 *)
Definition strip (pf n1 d1 n2 d2 A B:Z) : Prop := n1*pf*B<d1*A /\ d2*A<n2*pf*B.
Definition openStop (A B:Z) : Prop := let F:=1021*256*1021 in
 strip 1021 5 1 2401 472 A B \/ strip 1021 2400 421 601 103 A B \/ strip 1021 20 3 75 11 A B \/
 strip F 5 1 51825 10000 A B \/ strip F 52016 10000 52288 10000 A B \/ strip F 5698 1000 9 1 A B.
Theorem open_in_gap A B : 0<B -> openStop A B -> lin3exf_stopx.gapx A B.
Proof. intros P H. unfold openStop,strip in H. cbv zeta in H. unfold lin3exf_stopx.gapx. lia. Qed.
(* the number statement of today for the stops: OPEN, presumably false *)
Definition AvoidOpenStop (K:nat) : Prop := forall k Q,(K<=k)%nat -> (k mod 4<>1)%nat -> 1<=Q -> lin3exd_stop.window (2^pK k) (measured k (Z.to_nat Q)) -> ~openStop (2^pK k) (measured k (Z.to_nat Q)).

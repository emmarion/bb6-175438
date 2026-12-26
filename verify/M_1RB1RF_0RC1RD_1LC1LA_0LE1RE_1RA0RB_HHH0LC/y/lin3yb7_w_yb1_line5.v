(* lin3yb7_w_yb1_line5 (stage lin3yb1, by hand): THE LINE LEVEL WITHOUT ROOT_miss_odd AND ROOT_miss_even, on lin3yb7_w_xy1_line4.line_level4.  k = level N = 1 mod 4, k >= 9.
   rootGap5     : lin3yb1_line2.rootGap2 without the two missing roots: ROOT_extra, ROOT_occ_one, ROOT_three_high, ROOT_three_tall.
   miss_step    : a missing root (AP < x < toll, any C mod 4), any exit of the line, rows five visits later: stepFrom N, or ownGap4 k.
   four_ends5, line_rests5 : lin3yb7_w_xy1_line4.four_ends, line_rests4 with rootGap5.
   line_level5  : stepAt k, or lineGap3 k, or rootGap5 k, or rowsGapL4 k.   gap5_in : its list lies in the list of line_level4.
   No level by itself, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e9_unit lin3e584_row lin3e227_upper lin3e573_order lin3e570_row lin3e659_bound lin3e257_measured lin3h15_e504_hist lin3h92_meter lin3h68_root lin3f27_link lin3f27_fold lin3x03_mid lin3x10_root lin3ya3_z_xs4_line lin3ya7_exit lin3ya7_step lin3ya7_rest lin3xw5_facts lin3xw5_cover lin3xw5_use lin3xx2_rest lin3xx2_cover lin3ya1_rung lin3ya1_cond lin3ex1_levels lin3yb1_own lin3yb1_root lin3yb1_line lin3yb1_line2 lin3yb7_w_yb1_line3 lin3yb7_w_xy1_line4 lin3yb7_w_yb1_grow5 lin3yb1_mlaw lin3yb1_mroot.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import lin3r_rules lin3e35_kap lin3e20_zone lin3e41_tow lin3e221_loop lin3e223_place.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootC := lin3yb1_own.rootC.
Local Notation rootS := lin3yb1_root.rootS.
Local Notation stepFrom := lin3ya7_rest.stepFrom.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation ownGap4 := lin3yb7_w_xy1_line4.ownGap4.
Local Notation rowsGapL4 := lin3yb7_w_xy1_line4.rowsGapL4.
Local Notation rootGap2 := lin3yb1_line2.rootGap2.
Local Notation lineGap3 := lin3yb7_w_yb1_line3.lineGap3.
Local Notation LinePass := lin3ya3_z_xs4_line.LinePass.
Local Notation lateStop := lin3xw5_cover.lateStop.
Local Notation goneStop := lin3ya7_rest.goneStop.
Local Notation leanStop := lin3xx2_rest.leanStop.
Local Opaque lin3h68_root.rootDateL lastTurnL.
Definition rootGap5 (k:nat) : Prop := lin3yb1_root.ROOT_extra k \/ lin3yb1_root.ROOT_occ_one k \/ lin3yb1_line2.ROOT_three_high k \/ lin3yb1_line2.ROOT_three_tall k.
Definition missing (k:nat) : Prop := lin3yb1_root.ROOT_miss_odd k \/ lin3yb1_root.ROOT_miss_even k.
Lemma gap2_split k : rootGap2 k <-> rootGap5 k \/ missing k.
Proof. unfold lin3yb1_line2.rootGap2,rootGap5,missing. tauto. Qed.
(* a missing root does not pay at C *)
Lemma miss_start k : missing k -> rootS k=S (rootC k).
Proof.
 intro H. unfold lin3yb1_root.rootS. destruct (lin3yb1_root.pays_dec k) as [Py|_];[exfalso|reflexivity].
 destruct H as [(_ & Np & _)|(Ev & Pr & _)];[exact (Np Py)|]. destruct (lin3x10_root.half_even _ Ev) as (Mk & _). unfold lin3yb1_root.rootX in Pr. rewrite Mk in Pr.
 destruct Py as [A|[A _]];[|lia]. change (lin3e227_upper.tollL (upperP k)<=lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) (rootC k) (rootC k/2))%Z in A. lia.
Qed.
Section Level.
Variable N : nat.
Local Notation k := (level N).
Local Notation Q := (lastTurnL (level N)).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Theorem miss_step z QE fr qe : N=S (S (S (S z))) -> 1<=z -> k=S z+7 -> Q<=QE<=S Q -> (lin3e573_order.valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upperP k))%Z -> lin3ya7_exit.lineExit N (S QE) fr qe -> fr<>lin3f27_link.FV ->
 (forall ws,rowsGrow ws+rowGrow (d0 N) (r0 N) (rootS k) (S QE)<=8*topT N (S z) -> lin3ya7_step.winOK N (S z) (rootS k) (S QE) qe (rowsGrow ws+rowGrow (d0 N) (r0 N) (rootS k) (S QE))) ->
 missing k -> stepFrom N \/ ownGap4 k.
Proof.
 intros EN Z1 Kz Hq Zq Ex Nf Win Ms.
 pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg. pose proof (lin3yb1_own.own_band N _ Kz K9) as (_ & _ & _ & B4 & B5 & _).
 assert (Q2:S QE<=2*upperP k). { assert (Pu:upperP k=8*P0K k+16) by (unfold upperP,Pnx,PK;clear;lia). rewrite Pu. revert B4 B5 Hq. generalize (4^(5+S z)) (P0K k) Q. clear. intros. lia. }
 destruct (lin3yb7_w_yb1_grow5.rows6 N K9 K41 (5+QE) ltac:(lia)) as [R|G];[left|right;exact G].
 assert (Lw:lin3yb1_mroot.lawful N) by (destruct Ms as [Ms|Ms];[exact (lin3yb1_mroot.miss_odd N _ Kz K9 K41 Ms)|exact (lin3yb1_mroot.miss_even N _ Kz K9 K41 Ms)]).
 destruct Lw as (Br & f & RL). rewrite (miss_start k Ms) in R,Win.
 exact (lin3yb1_mlaw.step_ofX N z (rootM k) (S (rootC k)) QE _ Br f fr qe EN Z1 K9 K41 (lin3yb1_own.own_open N K9) ltac:(lia) ltac:(lia) Q2 Zq RL Ex Nf R Win).
Qed.
(* any exit *)
Theorem behind5 z QE fr qe : N=S (S (S (S z))) -> 1<=z -> k=S z+7 -> Q<=QE<=S Q -> (lin3e573_order.valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upperP k))%Z -> lin3ya7_exit.lineExit N (S QE) fr qe -> fr<>lin3f27_link.FV ->
 (forall ws,rowsGrow ws+rowGrow (d0 N) (r0 N) (rootS k) (S QE)<=8*topT N (S z) -> lin3ya7_step.winOK N (S z) (rootS k) (S QE) qe (rowsGrow ws+rowGrow (d0 N) (r0 N) (rootS k) (S QE))) ->
 stepFrom N \/ rootGap5 k \/ ownGap4 k.
Proof.
 intros EN Z1 Kz Hq Zq Ex Nf Win. destruct (lin3yb7_w_xy1_line4.behind N K9 K41 z QE fr qe EN Z1 Kz Hq Zq Ex Nf Win) as [S|[G|G]];[left;exact S| |right;right;exact G].
 apply gap2_split in G. destruct G as [G|G];[right;left;exact G|]. destruct (miss_step z QE fr qe EN Z1 Kz Hq Zq Ex Nf Win G) as [S|O];[left;exact S|right;right;exact O].
Qed.
Theorem four_ends5 : LinePass N \/ lateStop N \/ goneStop N \/ leanStop N -> stepFrom N \/ rootGap5 k \/ ownGap4 k.
Proof.
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). assert (K7:7<=k) by lia.
 pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. assert (Lt:rootS k<Q) by lia.
 pose proof (lin3xw5_facts.kept_at_last k K9) as Zq. unfold lin3xw5_facts.mark0 in Zq.
 pose proof (lin3yb1_own.own_full N _ Kz K9 K41 _ Sr) as Sf. pose proof (lin3yb1_own.own_lift N _ Kz K9 K41 _ Sr) as Sl.
 intros [(fr0 & qe & Pa & Near)|[(LP & V)|[(LP & Toll & Fee)|LS]]].
 - refine (behind5 z Q _ _ EN Z1 Kz ltac:(lia) Zq (lin3ya7_exit.exit_pass N K7 fr0 qe Pa) ltac:(destruct fr0;discriminate) _). intros ws G. exact (lin3ya7_step.win_pass N (S z) _ qe ws Kz Sf Near G).
 - refine (behind5 z (S Q) _ _ EN Z1 Kz ltac:(lia) V (lin3ya7_exit.exit_late N K7 LP) ltac:(destruct (Nat.even _);discriminate) _). intros ws G. exact (lin3ya7_step.win_late N (S z) _ ws Kz Sl G).
 - refine (behind5 z Q _ _ EN Z1 Kz ltac:(lia) Zq (lin3ya7_exit.exit_gone N K7 LP Toll Fee) ltac:(discriminate) _).
   intros ws G. exact (lin3ya7_rest.win_gone N (S z) _ _ Kz Lt Sl (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))).
 - destruct (lin3xx2_rest.lean_exit N K9 LS) as (Ex & _). refine (behind5 z Q _ _ EN Z1 Kz ltac:(lia) Zq Ex ltac:(discriminate) _).
   intros ws G. exact (lin3ya7_rest.win_gone N (S z) _ _ Kz Lt Sl (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))).
Qed.
End Level.
Lemma ends_at5 k : 9<=k -> k mod 4=1 -> LinePass (k-4) \/ lateStop (k-4) \/ goneStop (k-4) \/ leanStop (k-4) -> stepFrom (k-4) \/ rootGap5 k \/ rowsGapL4 k.
Proof.
 intros K9 K41 H. pose proof (lin3yb1_line.level_four k K9) as E. pose proof (four_ends5 (k-4) ltac:(rewrite E;exact K9) ltac:(rewrite E;exact K41) H) as F. rewrite E in F. unfold rowsGapL4. tauto.
Qed.
Theorem line_rests5 k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests (fun j=>rootGap5 j \/ rowsGapL4 j) k.
Proof. intros K9 K41. pose proof (ends_at5 k K9 K41) as F. unfold lin3xw5_use.lineRests. cbv zeta. split;[|split];intro H;apply F;tauto. Qed.
(* THE LINE LEVEL *)
Theorem line_level5 k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ lineGap3 k \/ rootGap5 k \/ rowsGapL4 k.
Proof.
 intros K9 K41. pose proof (lin3ya1_rung.line_off_gaps6 _ k K9 K41 (line_rests5 k K9 K41)) as C. unfold lin3ya1_rung.lineGap6 in C. unfold lineGap3.
 assert (Le:lin3xw5_cover.LINE_lean k -> lin3ex1_levels.stepAt k \/ rootGap5 k \/ rowsGapL4 k).
 { intro H. pose proof (lin3yb1_line.level_four k K9) as E. assert (LS:leanStop (k-4)) by (apply lin3xx2_cover.lean_kind;rewrite E;assumption).
   destruct (ends_at5 k K9 K41 ltac:(tauto)) as [S|G];[left;exact (lin3ya1_cond.line_stepAt k K9 K41 S)|right;exact G]. }
 tauto.
Qed.
(* THE LIST LIES IN THE LIST OF line_level4 *)
Theorem gap5_in k : lineGap3 k \/ rootGap5 k \/ rowsGapL4 k -> lineGap3 k \/ rootGap2 k \/ rowsGapL4 k.
Proof. intros [G|[G|G]];[tauto|right;left;apply gap2_split;tauto|tauto]. Qed.

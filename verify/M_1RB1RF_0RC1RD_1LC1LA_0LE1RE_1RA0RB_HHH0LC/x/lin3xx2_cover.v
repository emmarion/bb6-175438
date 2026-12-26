(* lin3xx2_cover (stage lin3xx2, by hand): LINE_lean LEAVES EVERY LINE COVER.
   late_kind       : R > 75/11 on the line: one of the three endings lateStop, leanStop, goneStop, always; lean_kind : LINE_lean k is leanStop.
   line_stop_cover_lean : LineGood, leanStop, or LINE_two, LINE_four, LINE_quad (lin3xw5_quad's cover without its last gap).
   ends_step       : lin3yb1's root and rows covers behind the leaned ending: stepFrom, or rootGap, or ownGap.
   lean_off        : ANY line statement with LINE_lean k as one alternative loses it, at the price of the root and row gaps of the level (this serves the later covers unchanged).
   line_level_lean : stepAt k, or LINE_two, LINE_four_low, LINE_rung, or rootGap, or rowsGapE k.
   No level by itself, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e83_law lin3e9_unit lin3e573_order lin3e584_row lin3h17_e546_gate lin3h05_origin lin3h92_meter lin3h15_e504_hist lin3e257_measured lin3f27_link lin3xw5_facts lin3xw5_cover lin3xw5_quad lin3xx2_exit lin3xx2_rest lin3ya7_exit lin3ya7_rest lin3ya9_lcover lin3ya1_rung lin3ya1_cond lin3ex1_levels lin3yb1_own lin3yb1_root lin3yb1_cover lin3yb1_line.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootS := lin3yb1_root.rootS.
Local Notation rootGap := lin3yb1_root.rootGap.
Local Notation ownGap := lin3yb1_line.ownGap.
Local Notation leanStop := lin3xx2_rest.leanStop.
Local Notation lateStop := lin3xw5_cover.lateStop.
Local Notation goneStop := lin3ya7_rest.goneStop.
Local Notation stepFrom := lin3ya7_rest.stepFrom.
Local Notation meas k := (266864896*lin3h92_meter.measuredL k (lastTurnL k))%Z.
Local Opaque lin3h68_root.rootDateL lastTurnL lin3h92_meter.measuredL lin3e83_law.pK.
Section Line.
Variable N : nat.
Local Notation k := (level N).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Theorem late_kind : (75*meas k<11*2^lin3e83_law.pK k)%Z -> (2^lin3e83_law.pK k<=160*meas k)%Z -> lateStop N \/ leanStop N \/ goneStop N.
Proof.
 intros L H. pose proof (lin3xw5_facts.y_pos k ltac:(clear - K9;lia)) as P. apply (lin3xx2_rest.late_split N K9).
 - exact (lin3ya7_exit.late_full N K41 K9 (lin3xw5_cover.full_line N K9 L H)).
 - clear - L P. revert L P. generalize (lin3h92_meter.measuredL k (lastTurnL k)) (2^lin3e83_law.pK k)%Z. intros. lia.
Qed.
Theorem lean_kind : lin3xw5_cover.LINE_lean k -> leanStop N.
Proof. intros ((L & H) & B). exact (conj (lin3ya7_exit.late_full N K41 K9 (lin3xw5_cover.full_line N K9 L H)) B). Qed.
Theorem line_stop_cover_lean : lin3xw5_cover.LineGood N \/ leanStop N \/ lin3xw5_cover.LINE_two k \/ lin3xw5_cover.LINE_four k \/ lin3xw5_quad.LINE_quad k.
Proof. pose proof (lin3xw5_quad.line_stop_cover_quad N K9 K41) as C. pose proof lean_kind as F. tauto. Qed.
Theorem ends_step : leanStop N -> stepFrom N \/ rootGap k \/ ownGap k.
Proof.
 intros LS. destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). assert (K7:7<=k) by lia.
 pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 pose proof (lin3yb1_own.own_open N K9) as Lf.
 assert (Lt:rootS k<lastTurnL k) by lia. assert (Big:2*(8*k+64)<=rootS k) by lia.
 assert (Lim:forall q,q<=4*rootM k+11 -> @lin3h17_e546_gate.rootLimit true k q) by (intros q H;apply (lin3yb1_own.own_limit N _ Kz);lia).
 assert (Room:forall q,q<=4*rootM k+11 -> lin3h05_origin.roomAtO true N q) by (intros q H;apply (lin3yb1_own.own_room N _ Kz K9 K41);lia).
 destruct (lin3xx2_rest.lean_exit N K9 LS) as (Ex & Zq). pose proof (lin3yb1_own.own_lift N _ Kz K9 K41 _ Sr) as Sl.
 destruct (lin3yb1_root.root_cover N _ Kz K9 K41 (lastTurnL k) ltac:(lia) Zq) as [(h & Br & f & RL)|G];[|right;left;exact G].
 destruct (lin3yb1_cover.line_rows_cover N (rootM k) (rootS k) (lastTurnL k) K9 Lf Lim Room ltac:(lia)) as [R|G];[left|right;right;exact (lin3yb1_line.own_gap N _ _ (lastTurnL k) Kz K9 Sr ltac:(lia) G)].
 refine (lin3yb1_line.step_of N z _ _ (lastTurnL k) (lastTurnL k) h Br f _ _ EN Z1 K9 K41 Lf Big ltac:(lia) Zq RL Ex ltac:(discriminate) R _).
 intros ws G. exact (lin3ya7_rest.win_gone N (S z) _ _ Kz Lt Sl (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))).
Qed.
End Line.
(* the row gap, asked for behind any of the four endings *)
Definition rowsGapE (k:nat) : Prop := (lin3ya3_z_xs4_line.LinePass (k-4) \/ lateStop (k-4) \/ goneStop (k-4) \/ leanStop (k-4)) /\ ownGap k.
Theorem lean_off k (X:Prop) : 9<=k -> k mod 4=1 -> X \/ lin3xw5_cover.LINE_lean k -> X \/ lin3ex1_levels.stepAt k \/ rootGap k \/ (leanStop (k-4) /\ ownGap k).
Proof.
 intros K9 K41 [H|H];[left;exact H|right]. pose proof (lin3yb1_line.level_four k K9) as E.
 assert (LS:leanStop (k-4)) by (apply lean_kind;rewrite E;assumption).
 pose proof (ends_step (k-4) ltac:(rewrite E;exact K9) ltac:(rewrite E;exact K41) LS) as F. rewrite E in F.
 destruct F as [S|[G|G]];[left;exact (lin3ya1_cond.line_stepAt k K9 K41 S)|tauto|tauto].
Qed.
Theorem line_level_lean k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ (lin3xw5_cover.LINE_two k \/ lin3ya9_lcover.LINE_four_low k \/ lin3ya1_rung.LINE_rung k) \/ rootGap k \/ rowsGapE k.
Proof.
 intros K9 K41. pose proof (lin3yb1_line.line_level k K9 K41) as C. unfold lin3ya1_rung.lineGap6 in C. unfold lin3yb1_line.rowsGapL in C. unfold rowsGapE.
 pose proof (lean_off k False K9 K41) as F. tauto.
Qed.

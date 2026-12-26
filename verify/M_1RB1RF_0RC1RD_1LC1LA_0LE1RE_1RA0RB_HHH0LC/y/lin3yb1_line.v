(* lin3yb1_line (stage lin3yb1, by hand): THE LINE LEVEL FROM ITS OWN NUMBERS, k = level N = 1 mod 4, k >= 9: no record, no table, no test, no hypothesis on root or rows.
   m = rootM k, CR = rootS k (lin3yb1_own, lin3yb1_root), Q = lastTurnL k.
   ownGap k   : the rows cover's gap at m = rootM k, a function of k only (no record, no "exists r"); the growth gap is proved away (own_gap, by lin3yb1_grow).
   rowsGapL k : one of the endings LinePass, lateStop, goneStop of lin3xw5 holds, and ownGap k.
   step_of    : a root law, rows and an exit give stepFrom (lin3ya7_rest.exit_rest).
   line_rests : lineRests (rootGap or rowsGapL) k.      line_level : stepAt k, or lineGap6 k, or rootGap k, or rowsGapL k.
   record_own : a record whose root test gives a rootFact has these numbers, so a gap at a tested record is a gap at them.
   No level by itself, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e9_unit lin3e584_row lin3ex6_open lin3h17_e546_gate lin3h05_origin lin3e227_upper lin3e573_order lin3e257_measured lin3h15_e504_hist lin3h92_meter lin3f27_link lin3f27_fold lin3x03_tape lin3x03_mid lin3x32_frame lin3x07_site lin3x10_leanroot lin3x31_empty lin3h68_root lin3ya3_z_xs4_line lin3ya7_exit lin3ya7_step lin3ya7_rest lin3xg2_level lin3xw5_facts lin3xw5_cover lin3xw5_use lin3ya1_rung lin3ex1_levels lin3yb1_grow lin3yb1_own lin3yb1_root lin3yb1_cover.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place lin3ex6u_base.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootS := lin3yb1_root.rootS.
Local Notation rootGap := lin3yb1_root.rootGap.
Local Notation LROWGAP := lin3yb1_cover.LROWGAP.
Local Notation stepFrom := lin3ya7_rest.stepFrom.
Local Notation rowsGiven := lin3ya7_rest.rowsGiven.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Opaque lin3h68_root.rootDateL lastTurnL.
(* THE ROW GAP OF THE LEVEL: the rows cover's gap at m = rootM k, functions of k only.  The growth gap is gone (lin3yb1_grow.grow_own), so neither CR nor the last visit occurs any more: the ending only decides whether the gap is asked for. *)
Definition ownGap (k:nat) : Prop := let m:=rootM k in
 lin3yb1_cover.GAP_miss k m \/ lin3yb1_cover.GAP_edge k m \/ lin3yb1_cover.GAP_spent_high k m \/ lin3yb1_cover.GAP_carry_line k m \/ lin3yb1_cover.GAP_spent_mid k m \/ lin3yb1_cover.GAP_corner k m \/ lin3yb1_cover.GAP_two_tie k m \/ lin3yb1_cover.ROWGAP_date k m.
Definition rowsGapL (k:nat) : Prop := (lin3ya3_z_xs4_line.LinePass (k-4) \/ lin3xw5_cover.lateStop (k-4) \/ lin3ya7_rest.goneStop (k-4)) /\ ownGap k.
Theorem own_gap n z CR QE : level n=z+7 -> 9<=level n -> lin3yb1_own.rootC (level n)<=CR<=S (lin3yb1_own.rootC (level n)) -> lastTurnL (level n)<=QE<=S (lastTurnL (level n)) ->
 LROWGAP n (rootM (level n)) CR QE -> ownGap (level n).
Proof.
 intros Kz K9 Hc Hq G. unfold ownGap. cbv zeta. unfold lin3yb1_cover.LROWGAP in G. cbv zeta in G.
 assert (T:{lin3yb1_date.topDatesL (level n) (rootM (level n))}+{~lin3yb1_date.topDatesL (level n) (rootM (level n))}) by (unfold lin3yb1_date.topDatesL;lin3yb1_cover.dec).
 destruct T as [T|T];[|unfold lin3yb1_cover.ROWGAP_date;tauto]. pose proof (lin3yb1_grow.grow_own n z CR QE Kz K9 T Hc Hq). tauto.
Qed.
Definition owngap_dec k : {ownGap k}+{~ownGap k}.
Proof.
 unfold ownGap,lin3yb1_cover.GAP_miss,lin3yb1_cover.GAP_edge,lin3yb1_cover.GAP_spent_high,lin3yb1_cover.GAP_carry_line,lin3yb1_cover.GAP_spent_mid,lin3yb1_cover.GAP_corner,lin3yb1_cover.GAP_two_tie,lin3yb1_cover.ROWGAP_date,lin3yb1_date.GAP_low_cut,lin3yb1_date.topDatesL,
  lin3yb1_kind.row_miss,lin3yb1_kind.row_edge,lin3yb1_kind.row_carry,lin3yb1_kind.row_high2,lin3yb1_kind.row_mid2,lin3yb1_kind.row_corner. cbv zeta. lin3yb1_cover.dec.
Defined.
(* a law, rows and an exit: the step *)
Theorem step_of N z m CR QE QE' h Br f fr qe : N=S (S (S (S z))) -> 1<=z -> 9<=level N -> level N mod 4=1 -> lin3ex6_open.openReady (level N) -> 2*(8*level N+64)<=CR -> CR<=QE ->
 (lin3e573_order.valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upperP (level N)))%Z -> lin3ya7_step.rootLaw N m CR h Br (f,3) -> lin3ya7_exit.lineExit N (S QE) fr qe -> fr<>lin3f27_link.FV ->
 rowsGiven N m CR QE' -> (forall ws,rowsGrow ws+rowGrow (d0 N) (r0 N) CR (S QE')<=8*topT N (S z) -> lin3ya7_step.winOK N (S z) CR (S QE) qe (rowsGrow ws+rowGrow (d0 N) (r0 N) CR (S QE))) ->
 stepFrom N.
Proof.
 intros EN Z1 K9 K41 Lf Big Late Zero RL Ex Nf (lc & lt & qs & hc & P & g & ws & all & Orb & Sh & Len & Gr & Lk) Win src dst0 Start Run En. subst N.
 change (lin3x32_frame.lineEntry (S (S (S z))) (z-0) dst0) in En. rewrite Nat.sub_0_r in En.
 refine (lin3ya7_rest.exit_rest z m CR h Br f QE fr qe src dst0 Z1 K9 K41 Lf Big Late Zero RL Ex Nf _ Start Run En).
 do 8 eexists. split;[exact Orb|]. split;[exact Sh|]. split;[exact Len|]. split;[exact (Win _ Gr)|]. intros lo hi. exact (Lk f lo hi).
Qed.
Section Level.
Variable N : nat.
Local Notation k := (level N).
Local Notation Q := (lastTurnL (level N)).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Lemma split_z : exists z,N=S (S (S (S z))) /\ 1<=z /\ k=S z+7.
Proof. exists (N-4). unfold level in *. lia. Qed.
Theorem three_ends : (lin3ya3_z_xs4_line.LinePass N -> stepFrom N \/ rootGap k \/ ownGap k) /\
 (lin3xw5_cover.lateStop N -> stepFrom N \/ rootGap k \/ ownGap k) /\
 (lin3ya7_rest.goneStop N -> stepFrom N \/ rootGap k \/ ownGap k).
Proof.
 destruct split_z as (z & EN & Z1 & Kz). assert (K7:7<=k) by lia.
 pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 pose proof (lin3yb1_own.own_open N K9) as Lf.
 assert (Lt:rootS k<Q) by lia. assert (Big:2*(8*k+64)<=rootS k) by lia.
 assert (Lim:forall q,q<=4*rootM k+11 -> @lin3h17_e546_gate.rootLimit true k q) by (intros q H;apply (lin3yb1_own.own_limit N _ Kz);lia).
 assert (Room:forall q,q<=4*rootM k+11 -> lin3h05_origin.roomAtO true N q) by (intros q H;apply (lin3yb1_own.own_room N _ Kz K9 K41);lia).
 pose proof (lin3xw5_facts.kept_at_last k K9) as Zq. unfold lin3xw5_facts.mark0 in Zq.
 pose proof (lin3yb1_own.own_full N _ Kz K9 K41 _ Sr) as Sf. pose proof (lin3yb1_own.own_lift N _ Kz K9 K41 _ Sr) as Sl.
 split;[|split].
 - intros (fr0 & qe & Pa & Near).
   destruct (lin3yb1_root.root_cover N _ Kz K9 K41 Q ltac:(lia) Zq) as [(h & Br & f & RL)|G];[|right;left;exact G].
   destruct (lin3yb1_cover.line_rows_cover N (rootM k) (rootS k) Q K9 Lf Lim Room ltac:(lia)) as [R|G];[left|right;right;exact (own_gap N _ _ Q Kz K9 Sr ltac:(lia) G)].
   refine (step_of N z _ _ Q Q h Br f (lin3x03_tape.settle fr0) qe EN Z1 K9 K41 Lf Big ltac:(lia) Zq RL (lin3ya7_exit.exit_pass N K7 fr0 qe Pa) ltac:(destruct fr0;discriminate) R _).
   intros ws G. exact (lin3ya7_step.win_pass N (S z) _ qe ws Kz Sf Near G).
 - intros (LP & V).
   destruct (lin3yb1_root.root_cover N _ Kz K9 K41 (S Q) ltac:(lia) V) as [(h & Br & f & RL)|G];[|right;left;exact G].
   destruct (lin3yb1_cover.line_rows_cover N (rootM k) (rootS k) (S Q) K9 Lf Lim Room ltac:(lia)) as [R|G];[left|right;right;exact (own_gap N _ _ (S Q) Kz K9 Sr ltac:(lia) G)].
   refine (step_of N z _ _ (S Q) (S Q) h Br f _ _ EN Z1 K9 K41 Lf Big ltac:(lia) V RL (lin3ya7_exit.exit_late N K7 LP) ltac:(destruct (Nat.even _);discriminate) R _).
   intros ws G. exact (lin3ya7_step.win_late N (S z) _ ws Kz Sl G).
 - intros (LP & Toll & Fee).
   destruct (lin3yb1_root.root_cover N _ Kz K9 K41 Q ltac:(lia) Zq) as [(h & Br & f & RL)|G];[|right;left;exact G].
   destruct (lin3yb1_cover.line_rows_cover N (rootM k) (rootS k) Q K9 Lf Lim Room ltac:(lia)) as [R|G];[left|right;right;exact (own_gap N _ _ Q Kz K9 Sr ltac:(lia) G)].
   refine (step_of N z _ _ Q Q h Br f _ _ EN Z1 K9 K41 Lf Big ltac:(lia) Zq RL (lin3ya7_exit.exit_gone N K7 LP Toll Fee) ltac:(discriminate) R _).
   intros ws G. exact (lin3ya7_rest.win_gone N (S z) _ _ Kz Lt Sl (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))).
Qed.
End Level.
Lemma level_four k : 9<=k -> level (k-4)=k. Proof. unfold level. lia. Qed.
Theorem line_rests k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests (fun j=>rootGap j \/ rowsGapL j) k.
Proof.
 intros K9 K41. pose proof (level_four k K9) as E. pose proof (three_ends (k-4) ltac:(rewrite E;exact K9) ltac:(rewrite E;exact K41)) as (P & L & G). rewrite E in P,L,G.
 unfold lin3xw5_use.lineRests,rowsGapL. cbv zeta. split;[|split];intro H;[pose proof (P H)|pose proof (L H)|pose proof (G H)];tauto.
Qed.
(* THE LINE LEVEL, no hypothesis left *)
Theorem line_level k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ lin3ya1_rung.lineGap6 k \/ rootGap k \/ rowsGapL k.
Proof. intros K9 K41. exact (lin3ya1_rung.line_off_gaps6 _ k K9 K41 (line_rests k K9 K41)). Qed.
(* a record whose root is a fact of the level has the level's numbers *)
Theorem record_own N r m : 9<=level N -> lin3xg2_level.rootFact N r m -> m=rootM (level N) /\ lT r=lin3yb1_own.rootT (level N).
Proof.
 intros K RF. assert (H:lin3h68_root.firstOverL true (level N) (lin3x03_mid.cutDate m (lT r)) /\ lT r<=3).
 { unfold lin3xg2_level.rootFact in RF. destruct (lR r).
   - destruct RF as (T & (A & B & _)). exact (conj (conj A B) T).
   - destruct RF as (T & (A & B & _) & _). rewrite T. assert (E:lin3x03_mid.cutDate m 0=4*m+12) by (unfold lin3x03_mid.cutDate;lia). rewrite E. split;[exact (conj A B)|lia].
   - destruct RF as (T & (A & B & _)). split;[exact (conj A B)|lia]. }
 destruct H as (O & T). pose proof (lin3h68_root.root_uniqueL true (level N) _ _ ltac:(lia) O (lin3yb1_own.own_over (level N) ltac:(lia))) as E.
 pose proof (lin3yb1_own.own_eq N (level N-7) ltac:(lia) K) as Ec. pose proof (proj2 (lin3yb1_own.own_date N (level N-7) ltac:(lia) K)) as T'. unfold lin3x03_mid.cutDate in E. lia.
Qed.

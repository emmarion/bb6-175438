(* lin3yb7_w_xy1_line4 (stage lin3xy1), written by work/lin3xy1/gen.py: THE LINE LEVEL OF lin3yb7_w_yb1_line3 (carrying rows stepped, no LINE_lean) WITHOUT GAP_corner: line_level4. No hypothesis; no level by itself, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e9_unit lin3e584_row lin3ex6_open lin3h17_e546_gate lin3h05_origin lin3e227_upper lin3e573_order lin3e257_measured lin3h15_e504_hist lin3h92_meter lin3f27_link lin3f27_fold lin3x03_tape lin3x03_mid lin3x32_frame lin3x07_site lin3x10_leanroot lin3x31_empty lin3h68_root lin3ya3_z_xs4_line lin3ya7_exit lin3ya7_step lin3ya7_rest lin3xg2_level lin3xw5_facts lin3xw5_cover lin3xw5_use lin3ya1_rung lin3ex1_levels lin3yb1_grow lin3yb1_own lin3yb1_root lin3yb1_cover.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place lin3ex6u_base.
From L3 Require lin3yb1_line lin3yb1_kind lin3yb1_kind2 lin3yb1_rows2 lin3yb1_step2 lin3yb1_low lin3yb1_grow2 lin3yb1_date lin3xf3_ofree lin3ya3_rows lin3ya7_third.
From L3 Require Import lin3e35_kap lin3ex6u_y01h_free lin3yb1_cover.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootS := lin3yb1_root.rootS.
Local Notation rootGap := lin3yb1_root.rootGap.
Local Notation stepFrom := lin3ya7_rest.stepFrom.
Local Notation rowsGiven := lin3ya7_rest.rowsGiven.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Opaque lin3h68_root.rootDateL lastTurnL.
Local Notation ownGap := lin3yb1_line.ownGap.
Local Notation rowsGapL := lin3yb1_line.rowsGapL.
Local Notation rootX := lin3yb1_root.rootX.
Local Notation rootT := lin3yb1_own.rootT.
Local Notation rootPays := lin3yb1_root.rootPays.
Local Notation rowsBumpedG := lin3yb1_rows2.rowsBumpedG.
Local Notation row_tall := lin3yb1_kind2.row_tall.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
From L3 Require lin3yb7_w_yb1_ckind lin3yb1_grow3 lin3yb1_line2 lin3xx2_rest lin3xx2_cover lin3ya9_lcover lin3ya1_cond.
Local Notation leanStop := lin3xx2_rest.leanStop.
Local Notation rootGap2 := lin3yb1_line2.rootGap2.
Local Notation low3 := lin3yb1_line2.low3.
Local Notation LinePass := lin3ya3_z_xs4_line.LinePass.
Local Notation lateStop := lin3xw5_cover.lateStop.
Local Notation goneStop := lin3ya7_rest.goneStop.
From L3 Require lin3yb7_w_yb1_line3 lin3yb7_w_xy1_ckind.
Local Notation lineGap3 := lin3yb7_w_yb1_line3.lineGap3.
Local Notation GAP_carry_top := lin3yb7_w_yb1_line3.GAP_carry_top.
Local Notation GAP_carry_mid := lin3yb7_w_yb1_line3.GAP_carry_mid.
Local Notation GAP_carry_tied := lin3yb7_w_yb1_line3.GAP_carry_tied.
Local Notation GAP_carry_tall := lin3yb7_w_yb1_line3.GAP_carry_tall.
(* THE ROW GAPS: lin3yb7_w_yb1_line3.ownGap3 without GAP_corner *)
Definition ownGap4 (k:nat) : Prop := let m:=rootM k in
 GAP_miss k m \/ GAP_edge k m \/ GAP_spent_high k m \/ (GAP_carry_top k m \/ GAP_carry_mid k m \/ GAP_carry_tied k m \/ GAP_carry_tall k m) \/ GAP_spent_mid k m \/ GAP_two_tie k m \/ ROWGAP_date k m.
Theorem own4_split k : lin3yb7_w_yb1_line3.ownGap3 k <-> ownGap4 k \/ GAP_corner k (rootM k).
Proof. unfold lin3yb7_w_yb1_line3.ownGap3,ownGap4. cbv zeta. tauto. Qed.
Definition own4_dec k : {ownGap4 k}+{~ownGap4 k}.
Proof.
 unfold ownGap4,GAP_miss,GAP_edge,GAP_spent_high,lin3yb7_w_yb1_line3.GAP_carry_top,lin3yb7_w_yb1_line3.GAP_carry_mid,lin3yb7_w_yb1_line3.GAP_carry_tied,lin3yb7_w_yb1_line3.GAP_carry_tall,GAP_spent_mid,GAP_two_tie,ROWGAP_date,lin3yb1_date.GAP_low_cut,lin3yb1_date.topDatesL,
  lin3yb7_w_yb1_ckind.carry_top,lin3yb7_w_yb1_ckind.carry_mid,lin3yb7_w_yb1_ckind.carry_tied,lin3yb7_w_yb1_ckind.carry_tall,lin3yb7_w_yb1_ckind.tallAt,
  lin3yb1_kind.row_miss,lin3yb1_kind.row_edge,lin3yb1_kind.row_carry,lin3yb1_kind.row_high2,lin3yb1_kind.row_mid2. cbv zeta. dec.
Defined.
Lemma own_off k : 9<=k -> ~ownGap4 k -> let m:=rootM k in lin3yb1_date.topDatesL k m /\ lin3yb1_date.lU k m 0<m /\ (forall i,i+5<=k -> ~lin3yb7_w_yb1_ckind.rowGapC k m i) /\
 exists c,c<k-6 /\ lin3ex6u_y01h_orbit.rowSizes k (lin3yb1_date.h2 k m) (lin3yb1_date.s2 k m) c (lin3yb1_date.hf k m) (lin3yb1_date.sf k m) /\ lin3ex6u_y01h_orbit.rowTies (k-6) c (lin3yb1_date.hf k m) (lin3yb1_date.sf k m).
Proof.
 intros K9 NG m. unfold ownGap4 in NG. cbv zeta in NG. fold m in NG.
 assert (Dd:{lin3yb1_date.topDatesL k m}+{~lin3yb1_date.topDatesL k m}) by (unfold lin3yb1_date.topDatesL;dec).
 destruct Dd as [Tp|Tp];[|exfalso;apply NG;do 6 right;right;exact Tp].
 split;[exact Tp|]. split;[destruct (lt_dec (lin3yb1_date.lU k m 0) m) as [H|H];[exact H|exfalso;apply NG;do 5 right;left;unfold GAP_two_tie;lia]|].
 split.
 - intros i I [G|[G|[G|[G|[G|[G|[G|G]]]]]]];apply NG;
   [left|right;left|do 2 right;left|do 4 right;left|do 3 right;left;left|do 3 right;left;right;left|do 3 right;left;right;right;left|do 3 right;left;right;right;right];exists i;split;assumption.
 - apply (lin3yb1_date.cut_index k m K9 Tp). intro L. apply NG. do 6 right;left. exact L.
Qed.
Section Level.
Variable N : nat.
Local Notation k := (level N).
Local Notation Q := (lastTurnL (level N)).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Theorem rows4 QE : Q<=QE<=S Q -> rowsGiven N (rootM k) (rootS k) QE \/ ownGap4 k.
Proof.
 intro Hq. destruct (own4_dec k) as [G|NG];[right;exact G|left]. destruct (own_off k K9 NG) as (Tp & NT & Ro & c & CM & Sz & Ti).
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 exact (lin3yb7_w_xy1_ckind.rows_offC N (rootM k) c (conj K9 (le_n _)) (lin3yb1_own.own_open N K9) (fun q H=>lin3yb1_own.own_limit N _ Kz K9 K41 q ltac:(lia)) Tp NT CM Sz Ti Ro
  (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(lia)) (rootS k) QE ltac:(lia) (lin3yb1_grow3.grow_ownC N _ (rootS k) QE Kz K9 Tp Sr Hq)).
Qed.
Theorem bumped4 QE : Q<=QE<=S Q -> low3 k -> rowsBumpedG N (rootM k) (rootS k) QE \/ row_tall k (rootM k) \/ ownGap4 k.
Proof.
 intros Hq (T3 & Np & L3). destruct (own4_dec k) as [G|NG];[right;right;exact G|]. destruct (own_off k K9 NG) as (Tp & NT & Ro & c & CM & Sz & Ti).
 assert (Td:{row_tall k (rootM k)}+{~row_tall k (rootM k)}) by (unfold lin3yb1_kind2.row_tall;dec). destruct Td as [T|Nt];[right;left;exact T|left].
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 assert (X15:(rootX k<=15*X k)%Z) by (pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia));lia).
 exact (lin3yb7_w_xy1_ckind.bumped_offC N (rootM k) c (conj K9 (le_n _)) (lin3yb1_own.own_open N K9) (fun q H=>lin3yb1_own.own_limit N _ Kz K9 K41 q ltac:(lia)) Tp NT CM Sz Ti Ro
  (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(lia)) (rootS k) QE ltac:(lia) (lin3yb1_grow3.grow_ownC N _ (rootS k) QE Kz K9 Tp Sr Hq) ltac:(lia) X15 Nt).
Qed.
Lemma gap_two : ~low3 k -> rootGap k -> rootGap2 k.
Proof.
 intros NL G. unfold lin3yb1_root.rootGap in G. unfold lin3yb1_line2.rootGap2. destruct G as [G|[G|[G|[G|G]]]];try tauto. do 4 right;left.
 destruct G as (A & B & D). split;[exact A|]. split;[exact B|]. split;[exact D|]. destruct (Z_le_dec (2*rootX k) (11*X k)) as [L|L];[exfalso;exact (NL (conj A (conj B L)))|lia].
Qed.
(* ANY EXIT *)
Theorem behind z QE fr qe : N=S (S (S (S z))) -> 1<=z -> k=S z+7 -> Q<=QE<=S Q -> (lin3e573_order.valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upperP k))%Z -> lin3ya7_exit.lineExit N (S QE) fr qe -> fr<>lin3f27_link.FV ->
 (forall ws,rowsGrow ws+rowGrow (d0 N) (r0 N) (rootS k) (S QE)<=8*topT N (S z) -> lin3ya7_step.winOK N (S z) (rootS k) (S QE) qe (rowsGrow ws+rowGrow (d0 N) (r0 N) (rootS k) (S QE))) ->
 stepFrom N \/ rootGap2 k \/ ownGap4 k.
Proof.
 intros EN Z1 Kz Hq Zq Ex Nf Win. assert (K7:7<=k) by lia.
 pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 pose proof (lin3yb1_own.own_open N K9) as Lf.
 assert (Ld:{low3 k}+{~low3 k}).
 { unfold lin3yb1_line2.low3. apply dec_and;[apply Nat.eq_dec|apply dec_and;[destruct (lin3yb1_root.pays_dec k) as [P|P];[right;tauto|left;exact P]|apply Z_le_dec]]. }
 destruct Ld as [L|NL].
 - destruct (bumped4 QE Hq L) as [R|[T|G]];[left|right;left;unfold lin3yb1_line2.rootGap2;do 5 right;exact (conj L T)|right;right;exact G]. destruct L as (T3 & Np & L3).
   assert (Es:rootS k=S (lin3x03_mid.cutDate (rootM k) 3)) by (unfold lin3yb1_root.rootS;destruct (lin3yb1_root.pays_dec k) as [Py|_];[contradiction|];unfold lin3x03_mid.cutDate;lia).
   assert (EC:lin3yb1_own.rootC k=4*rootM k+15) by lia. rewrite Es in R,Win. assert (Cv:lin3x03_mid.cutDate (rootM k) 3=lin3yb1_own.rootC k) by (unfold lin3x03_mid.cutDate;lia).
   exact (lin3yb1_line2.step_low N z (rootM k) QE QE fr qe EN Z1 K9 K41 Lf (lin3yb1_own.own_depth N _ Kz K9) ltac:(lia) ltac:(lia) Zq (lin3yb1_low.low_own N (rootM k) K7 EC ltac:(lia) L3)
    (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(lia)) Ex Nf R Win).
 - destruct (lin3yb1_root.root_cover N _ Kz K9 K41 QE ltac:(lia) Zq) as [(h & Br & f & RL)|G];[|right;left;exact (gap_two NL G)].
   destruct (rows4 QE Hq) as [R|G];[left|right;right;exact G].
   assert (B1:2*(8*k+64)<=rootS k) by lia. assert (B2:rootS k<=QE) by lia.
   exact (lin3yb1_line.step_of N z _ _ QE QE h Br f fr qe EN Z1 K9 K41 Lf B1 B2 Zq RL Ex Nf R Win).
Qed.
Theorem four_ends : LinePass N \/ lateStop N \/ goneStop N \/ leanStop N -> stepFrom N \/ rootGap2 k \/ ownGap4 k.
Proof.
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). assert (K7:7<=k) by lia.
 pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. assert (Lt:rootS k<Q) by lia.
 pose proof (lin3xw5_facts.kept_at_last k K9) as Zq. unfold lin3xw5_facts.mark0 in Zq.
 pose proof (lin3yb1_own.own_full N _ Kz K9 K41 _ Sr) as Sf. pose proof (lin3yb1_own.own_lift N _ Kz K9 K41 _ Sr) as Sl.
 intros [(fr0 & qe & Pa & Near)|[(LP & V)|[(LP & Toll & Fee)|LS]]].
 - refine (behind z Q _ _ EN Z1 Kz ltac:(lia) Zq (lin3ya7_exit.exit_pass N K7 fr0 qe Pa) ltac:(destruct fr0;discriminate) _). intros ws G. exact (lin3ya7_step.win_pass N (S z) _ qe ws Kz Sf Near G).
 - refine (behind z (S Q) _ _ EN Z1 Kz ltac:(lia) V (lin3ya7_exit.exit_late N K7 LP) ltac:(destruct (Nat.even _);discriminate) _). intros ws G. exact (lin3ya7_step.win_late N (S z) _ ws Kz Sl G).
 - refine (behind z Q _ _ EN Z1 Kz ltac:(lia) Zq (lin3ya7_exit.exit_gone N K7 LP Toll Fee) ltac:(discriminate) _).
   intros ws G. exact (lin3ya7_rest.win_gone N (S z) _ _ Kz Lt Sl (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))).
 - destruct (lin3xx2_rest.lean_exit N K9 LS) as (Ex & _). refine (behind z Q _ _ EN Z1 Kz ltac:(lia) Zq Ex ltac:(discriminate) _).
   intros ws G. exact (lin3ya7_rest.win_gone N (S z) _ _ Kz Lt Sl (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))).
Qed.
End Level.
Definition rowsGapL4 (k:nat) : Prop := (LinePass (k-4) \/ lateStop (k-4) \/ goneStop (k-4) \/ leanStop (k-4)) /\ ownGap4 k.
Lemma ends_at k : 9<=k -> k mod 4=1 -> LinePass (k-4) \/ lateStop (k-4) \/ goneStop (k-4) \/ leanStop (k-4) -> stepFrom (k-4) \/ rootGap2 k \/ rowsGapL4 k.
Proof.
 intros K9 K41 H. pose proof (lin3yb1_line.level_four k K9) as E. pose proof (four_ends (k-4) ltac:(rewrite E;exact K9) ltac:(rewrite E;exact K41) H) as F. rewrite E in F. unfold rowsGapL4. tauto.
Qed.
Theorem line_rests4 k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests (fun j=>rootGap2 j \/ rowsGapL4 j) k.
Proof. intros K9 K41. pose proof (ends_at k K9 K41) as F. unfold lin3xw5_use.lineRests. cbv zeta. split;[|split];intro H;apply F;tauto. Qed.
(* THE LINE LEVEL *)
Theorem line_level4 k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ lineGap3 k \/ rootGap2 k \/ rowsGapL4 k.
Proof.
 intros K9 K41. pose proof (lin3ya1_rung.line_off_gaps6 _ k K9 K41 (line_rests4 k K9 K41)) as C. unfold lin3ya1_rung.lineGap6 in C. unfold lineGap3.
 assert (Le:lin3xw5_cover.LINE_lean k -> lin3ex1_levels.stepAt k \/ rootGap2 k \/ rowsGapL4 k).
 { intro H. pose proof (lin3yb1_line.level_four k K9) as E. assert (LS:leanStop (k-4)) by (apply lin3xx2_cover.lean_kind;rewrite E;assumption).
   destruct (ends_at k K9 K41 ltac:(tauto)) as [S|G];[left;exact (lin3ya1_cond.line_stepAt k K9 K41 S)|right;exact G]. }
 tauto.
Qed.
(* THE SAME LIST AS lin3yb7_w_yb1_line3 LESS THE CORNER *)
Theorem gap4_in k : lineGap3 k \/ rootGap2 k \/ rowsGapL4 k -> lineGap3 k \/ rootGap2 k \/ lin3yb7_w_yb1_line3.rowsGapL3 k.
Proof. intros [G|[G|(E & G)]];[tauto|tauto|right;right;split;[exact E|apply own4_split;left;exact G]]. Qed.

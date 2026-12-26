(* lin3yb7_w_yb1_line8 (stage lin3yb1): THE LINE LEVEL WITHOUT ANY ROOT GAP.  k = 1 mod 4, k >= 9.
   high_step    : ROOT_three_high steps behind any exit of the line, or lin3yb7_w_yb1_line6.ownGap5: 15 A <= 352 X by lin3yb7_w_yb1_edge5.edge_step, 15 A > 352 X by the ladder, lin3yb1_ladder3.high_three (A = 12P+16+4 rootX, X = 4^P).
   line_rests8  : what the rung asks behind the stops, up to a row gap.
   line_level8  : stepAt k, or a row gap (lin3yb7_w_yb1_line6.rowsGapL5 k).   No stop gap, no root gap.   gap8_in : its list lies in the list of lin3yb7_w_yb1_line7s.line_level7s.
   No level by itself, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e9_unit lin3e772_index lin3ex1_levels lin3h92_meter lin3h68_root lin3ya3_z_xs4_line lin3ya7_rest lin3xw5_cover lin3xw5_use lin3xx2_rest lin3xx2_cover lin3ya1_rung lin3ya1_cond lin3yb7_w_xy5_cover lin3yb1_own lin3yb1_root lin3yb1_line lin3yb1_line2 lin3yb7_w_yb1_line3 lin3yb7_w_yb1_line6 lin3yb7_w_yb1_line7 lin3yb7_w_yb1_line7s lin3yb1_mnum lin3yb1_mroot lin3yb1_ladder3 lin3yb7_w_yb1_edge5.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e223_place.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation ROOT_extra := lin3yb1_root.ROOT_extra.
Local Notation ROOT_three_high := lin3yb1_line2.ROOT_three_high.
Local Notation rootX := lin3yb1_root.rootX.
Local Notation rowsGapL5 := lin3yb7_w_yb1_line6.rowsGapL5.
Local Notation ownGap5 := lin3yb7_w_yb1_line6.ownGap5.
Local Notation LinePass := lin3ya3_z_xs4_line.LinePass.
Local Notation lateStop := lin3xw5_cover.lateStop.
Local Notation goneStop := lin3ya7_rest.goneStop.
Local Notation leanStop := lin3xx2_rest.leanStop.
Local Notation charge := lin3e772_index.chargeAt.
Definition ladder3 (k:nat) : Prop := lin3yb1_own.rootT k=3 /\ ~lin3yb1_root.rootPays k /\ (rootX k<=lin3e9_unit.AP (upperP k))%Z /\ (352*4^Z.of_nat (upperP k)<15*charge (upperP k) (rootX k))%Z.
Theorem ladder_step : lin3yb7_w_yb1_line6.rootStep ladder3.
Proof.
 apply lin3yb7_w_yb1_line6.law_step. intros N z Kz K9 K41 (T3 & Np & Cap & Lo). split;[|exact (lin3yb1_ladder3.high_three N z Kz K9 K41 T3 Cap Lo)].
 unfold lin3yb1_root.rootS. destruct (lin3yb1_root.pays_dec (level N)) as [Py|_];[contradiction|reflexivity].
Qed.
Definition any3 (k:nat) : Prop := lin3yb7_w_yb1_edge5.edge3 k \/ ladder3 k.
Theorem high_any k : ROOT_three_high k -> any3 k.
Proof.
 intros (T3 & Np & Cap & _). destruct (Z_le_gt_dec (15*charge (upperP k) (rootX k)) (352*4^Z.of_nat (upperP k))) as [H|H];[left;exact (conj T3 (conj Np H))|right;exact (conj T3 (conj Np (conj Cap (Z.gt_lt _ _ H))))].
Qed.
Theorem any_step : lin3yb7_w_yb1_line6.rootStep any3.
Proof. exact (lin3yb7_w_yb1_line6.step_or _ _ lin3yb7_w_yb1_edge5.edge_step ladder_step). Qed.
Theorem high_step : lin3yb7_w_yb1_line6.rootStep ROOT_three_high.
Proof. intros N z QE fr qe K9 K41 EN Z1 Kz Hq Zq Ex Nf Win H. exact (any_step N z QE fr qe K9 K41 EN Z1 Kz Hq Zq Ex Nf Win (high_any _ H)). Qed.
Theorem four_ends8 N : 9<=level N -> level N mod 4=1 -> LinePass N \/ lateStop N \/ goneStop N \/ leanStop N -> lin3ya7_rest.stepFrom N \/ ownGap5 (level N).
Proof.
 intros K9 K41 H. destruct (lin3yb7_w_yb1_line7.extra_dec (level N)) as [Rx|Nx];[exact (lin3yb7_w_yb1_line7.extra_ends7 N K9 K41 Rx H)|].
 destruct (lin3yb7_w_yb1_line6.four_ends6 ROOT_three_high ROOT_extra (fun j _ _ G=>match G with or_introl a=>or_intror a | or_intror b=>or_introl b end) high_step N K9 K41 H) as [S|[G|G]];[left;exact S|contradiction|right;exact G].
Qed.
Lemma ends_at8 k : 9<=k -> k mod 4=1 -> LinePass (k-4) \/ lateStop (k-4) \/ goneStop (k-4) \/ leanStop (k-4) -> lin3ya7_rest.stepFrom (k-4) \/ rowsGapL5 k.
Proof.
 intros K9 K41 H. pose proof (lin3yb1_line.level_four k K9) as E. pose proof (four_ends8 (k-4) ltac:(rewrite E;exact K9) ltac:(rewrite E;exact K41) H) as F. rewrite E in F. unfold lin3yb7_w_yb1_line6.rowsGapL5. tauto.
Qed.
Theorem line_rests8 k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests rowsGapL5 k.
Proof. intros K9 K41. pose proof (ends_at8 k K9 K41) as F. unfold lin3xw5_use.lineRests. cbv zeta. split;[|split];intro H;apply F;tauto. Qed.
Theorem line_level8 k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ rowsGapL5 k.
Proof.
 intros K9 K41. apply (lin3yb7_w_xy5_cover.stop_off _ k K9 K41 (line_rests8 k K9 K41)).
 pose proof (lin3ya1_rung.line_off_gaps6 _ k K9 K41 (line_rests8 k K9 K41)) as C. unfold lin3ya1_rung.lineGap6 in C. unfold lin3yb7_w_yb1_line3.lineGap3.
 assert (Le:lin3xw5_cover.LINE_lean k -> lin3ex1_levels.stepAt k \/ rowsGapL5 k).
 { intro H. pose proof (lin3yb1_line.level_four k K9) as E. assert (LS:leanStop (k-4)) by (apply lin3xx2_cover.lean_kind;rewrite E;assumption).
   destruct (ends_at8 k K9 K41 ltac:(tauto)) as [S|G];[left;exact (lin3ya1_cond.line_stepAt k K9 K41 S)|right;exact G]. }
 tauto.
Qed.
Theorem gap8_in k : rowsGapL5 k -> ROOT_three_high k \/ rowsGapL5 k.
Proof. exact (@or_intror _ _). Qed.

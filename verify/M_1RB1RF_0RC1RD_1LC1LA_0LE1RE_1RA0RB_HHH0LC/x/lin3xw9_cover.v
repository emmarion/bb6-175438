(* lin3xw9_cover (stage lin3xw9): lin3xv6's cover without a date gap.
   ROWGAP_date k = (some row j: rU<13)  \/  ~topDates k   (lin3xv6_cover, after the bound 2(16k+80) left Fact / Good / row_low: stage lin3ya2, branch capfree)
   For every k >= 9 both cases are impossible (lin3xw3_low.no_low13, lin3xw9_top.top_dates): date_none.
   ROWGAP3 k = lin3xv6's first eight gaps, equivalent to ROWGAP for k >= 9 (gap_three, three_gap).
   rows_cover3 / rows_cover_again3 / step_or_rowgap3 / step_again_or_rowgap3: lin3xv6's four theorems with ROWGAP3 in place of ROWGAP. *)
From L3 Require lin3e671_law lin3e223_place lin3x05_guard lin3xt2_prod lin3ya3_z_xs4_stop lin3ya8_z_xt2_prod lin3ya6_parts lin3f27_link lin3ya3_z_xs4_product
  lin3xu0_row lin3xv6_cover lin3xv6_use lin3xw3_low lin3xw3_cover lin3xw9_top.
From Coq Require Import Arith Lia ZArith.
From L3 Require Import lin3e221_loop lin3ya1_cond.
Local Open Scope nat_scope.

Definition ROWGAP3 (k:nat) : Prop :=
 lin3xv6_cover.GAP_miss k \/ lin3xv6_cover.GAP_edge k \/ lin3xv6_cover.GAP_spent_high k \/ lin3xv6_cover.GAP_carry_high k \/ lin3xv6_cover.GAP_two_tie k \/
 lin3xv6_cover.GAP_carry_up k \/ lin3xv6_cover.GAP_carry_next k \/ lin3xv6_cover.GAP_carry_tall k.

Theorem date_none k z : k=z+7 -> 9<=k -> ~lin3xv6_cover.ROWGAP_date k.
Proof.
 intros K N [(j & J & L)|T].
 - exact (lin3xw3_low.no_low13 k z j K J L).
 - exact (T (lin3xw9_top.top_dates k N)).
Qed.

Theorem gap_three k z : k=z+7 -> 9<=k -> lin3xv6_cover.ROWGAP k -> ROWGAP3 k.
Proof.
 intros K N G. unfold lin3xv6_cover.ROWGAP in G. unfold ROWGAP3.
 destruct G as [G|[G|[G|[G|[G|[G|[G|[G|G]]]]]]]];
  [left|right;left|do 2 right;left|do 3 right;left|do 4 right;left|do 5 right;left|do 6 right;left|do 7 right|exfalso;exact (date_none k z K N G)];
  exact G.
Qed.

Theorem three_gap k : ROWGAP3 k -> lin3xv6_cover.ROWGAP k.
Proof.
 unfold ROWGAP3,lin3xv6_cover.ROWGAP. intros [G|[G|[G|[G|[G|[G|[G|G]]]]]]];
  [left|right;left|do 2 right;left|do 3 right;left|do 4 right;left|do 5 right;left|do 6 right;left|do 7 right;left];
  exact G.
Qed.

Lemma level_nine k z : k=z+7 -> 1<=z -> k mod 4=2 \/ k mod 4=3 -> 9<=k.
Proof. intros K Z R. destruct (Nat.eq_dec k 8) as [E|E];[rewrite E in R;cbn in R;lia|lia]. Qed.

Section Cover3.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (lin3e671_law.rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Rg : k mod 4=2 \/ k mod 4=3.

Theorem rows_cover3 : (exists ws,lin3ya6_parts.EntryB n0 z ws /\ forall f,lin3ya3_z_xs4_product.RowsOK n0 z f ws) \/ ROWGAP3 k.
Proof.
 destruct (lin3xv6_cover.rows_cover n0 z Kz Z1 Rg) as [E|G];[left;exact E|right;exact (gap_three k z Kz (level_nine k z Kz Z1 Rg) G)].
Qed.

Theorem rows_cover_again3 : C mod 4=3 -> (lin3x05_guard.contact k<=15*4^Z.of_nat (lin3e223_place.upperP k))%Z ->
 (exists ws ws1,lin3ya6_parts.EntryAgain n0 z ws ws1 /\ lin3ya3_z_xs4_product.RowsOK n0 z lin3f27_link.FE ws1) \/ ROWGAP3 k \/ lin3xv6_cover.COUPLED_K3 k \/ lin3xv6_cover.GAP_again_tall k.
Proof.
 intros M X. destruct (lin3xv6_cover.rows_cover_again n0 z Kz Z1 Rg M X) as [E|[G|G]];
  [left;exact E|right;left;exact (gap_three k z Kz (level_nine k z Kz Z1 Rg) G)|right;right;exact G].
Qed.
End Cover3.

Theorem step_or_rowgap3 n0 z mm R : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> lin3ya3_z_xs4_stop.StopOK (S n0) z mm -> lin3ya8_z_xt2_prod.WalkG n0 mm R -> lin3ya6_parts.RootLawB n0 R ->
 regStep n0 z \/ ROWGAP3 (level (S n0)).
Proof.
 intros Kz Z1 Rg St W L. destruct (lin3xv6_use.step_or_rowgap n0 z mm R Kz Z1 Rg St W L) as [S|G];[left;exact S|right;exact (gap_three _ z Kz (level_nine _ z Kz Z1 Rg) G)].
Qed.

Theorem step_again_or_rowgap3 n0 z mm R : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> lin3e671_law.rootDate (level (S n0)) mod 4=3 -> (lin3x05_guard.contact (level (S n0))<=15*4^Z.of_nat (lin3e223_place.upperP (level (S n0))))%Z ->
 lin3ya3_z_xs4_stop.StopOK (S n0) z mm -> lin3ya8_z_xt2_prod.WalkG n0 mm R -> lin3ya6_parts.RootLawAgain n0 R -> lin3xt2_prod.gF R=lin3f27_link.FE ->
 regStep n0 z \/ ROWGAP3 (level (S n0)) \/ lin3xv6_cover.COUPLED_K3 (level (S n0)) \/ lin3xv6_cover.GAP_again_tall (level (S n0)).
Proof.
 intros Kz Z1 Rg M X St W L F. destruct (lin3xv6_use.step_again_or_rowgap n0 z mm R Kz Z1 Rg M X St W L F) as [S|[G|G]];
  [left;exact S|right;left;exact (gap_three _ z Kz (level_nine _ z Kz Z1 Rg) G)|right;right;exact G].
Qed.

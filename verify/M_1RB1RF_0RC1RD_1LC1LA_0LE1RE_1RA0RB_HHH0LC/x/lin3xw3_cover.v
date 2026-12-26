(* lin3xw3_cover (stage lin3xw3): lin3xv6's cover with ROWGAP_date narrowed to ROWGAP_date2.
   ROWGAP_date k  = (some row j: rU<13)  \/  ~topDates k.
   ROWGAP_date2 k = ~(NatLow k /\ NatUp k):
     rU<13 never happens (lin3xw3_low.no_low13, every k);  topDates follows from NatLow and NatUp (lin3xw3_top.top_of, every k >= 8);
     what is left: one of the two price statements about single rows fails.  An untied row with a date under 2(16k+80) (GAP_low_cut) is no gap any more (lin3ya2_lean).
   rows_cover2 / rows_cover_again2 / step_or_rowgap2 / step_again_or_rowgap2 are lin3xv6's four theorems with ROWGAP2 in place of ROWGAP. *)
From L3 Require lin3e671_law lin3e223_place lin3x05_guard lin3xt2_prod lin3ya3_z_xs4_stop lin3ya8_z_xt2_prod lin3ya6_parts lin3f27_link lin3ya3_z_xs4_product
  lin3xu0_row lin3xv6_kind lin3xv6_cover lin3xv6_use lin3xw3_low lin3xw3_top.
From Coq Require Import Arith Lia ZArith.
From L3 Require Import lin3e221_loop lin3ya1_cond.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.

Definition GAP_low_cut (k:nat) : Prop := exists j,j+5<=k /\ rU k j<rM k j /\ rU k j<2*(16*k+80).
Definition ROWGAP_date2 (k:nat) : Prop := ~(lin3xw3_top.NatLow k /\ lin3xw3_top.NatUp k).
Definition ROWGAP2 (k:nat) : Prop :=
 lin3xv6_cover.GAP_miss k \/ lin3xv6_cover.GAP_edge k \/ lin3xv6_cover.GAP_spent_high k \/ lin3xv6_cover.GAP_carry_high k \/ lin3xv6_cover.GAP_two_tie k \/
 lin3xv6_cover.GAP_carry_up k \/ lin3xv6_cover.GAP_carry_next k \/ lin3xv6_cover.GAP_carry_tall k \/ ROWGAP_date2 k.

Theorem date_two k z : k=z+7 -> 1<=z -> lin3xv6_cover.ROWGAP_date k -> ROWGAP_date2 k.
Proof.
 intros K Z [(j & J & L)|T].
 - exfalso. exact (lin3xw3_low.no_low13 k z j K J L).
 - intros (Lo & Up). apply T. apply lin3xw3_top.top_of;[lia|exact Lo|exact Up].
Qed.

Theorem gap_two k z : k=z+7 -> 1<=z -> lin3xv6_cover.ROWGAP k -> ROWGAP2 k.
Proof.
 intros K Z G. unfold lin3xv6_cover.ROWGAP in G. unfold ROWGAP2.
 destruct G as [G|[G|[G|[G|[G|[G|[G|[G|G]]]]]]]];
  [left|right;left|do 2 right;left|do 3 right;left|do 4 right;left|do 5 right;left|do 6 right;left|do 7 right;left|do 8 right];
  try exact G. exact (date_two k z K Z G).
Qed.

(* with the two price statements, the low cut needs k >= 101: an untied row is then at least 3361 *)
Theorem low_cut_big k z : k=z+7 -> 1<=z -> lin3xw3_top.NatLow k -> lin3xw3_top.NatUp k -> GAP_low_cut k -> 101<=k.
Proof.
 intros K Z L U (j & J & T & B). pose proof (lin3xw3_top.untied_big k j ltac:(lia) L U J T). lia.
Qed.

Section Cover2.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (lin3e671_law.rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Rg : k mod 4=2 \/ k mod 4=3.

Theorem rows_cover2 : (exists ws,lin3ya6_parts.EntryB n0 z ws /\ forall f,lin3ya3_z_xs4_product.RowsOK n0 z f ws) \/ ROWGAP2 k.
Proof.
 destruct (lin3xv6_cover.rows_cover n0 z Kz Z1 Rg) as [E|G];[left;exact E|right;exact (gap_two k z Kz Z1 G)].
Qed.

Theorem rows_cover_again2 : C mod 4=3 -> (lin3x05_guard.contact k<=15*4^Z.of_nat (lin3e223_place.upperP k))%Z ->
 (exists ws ws1,lin3ya6_parts.EntryAgain n0 z ws ws1 /\ lin3ya3_z_xs4_product.RowsOK n0 z lin3f27_link.FE ws1) \/ ROWGAP2 k \/ lin3xv6_cover.COUPLED_K3 k \/ lin3xv6_cover.GAP_again_tall k.
Proof.
 intros M X. destruct (lin3xv6_cover.rows_cover_again n0 z Kz Z1 Rg M X) as [E|[G|G]];[left;exact E|right;left;exact (gap_two k z Kz Z1 G)|right;right;exact G].
Qed.
End Cover2.

Theorem step_or_rowgap2 n0 z mm R : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> lin3ya3_z_xs4_stop.StopOK (S n0) z mm -> lin3ya8_z_xt2_prod.WalkG n0 mm R -> lin3ya6_parts.RootLawB n0 R ->
 regStep n0 z \/ ROWGAP2 (level (S n0)).
Proof.
 intros Kz Z1 Rg St W L. destruct (lin3xv6_use.step_or_rowgap n0 z mm R Kz Z1 Rg St W L) as [S|G];[left;exact S|right;exact (gap_two _ z Kz Z1 G)].
Qed.

Theorem step_again_or_rowgap2 n0 z mm R : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> lin3e671_law.rootDate (level (S n0)) mod 4=3 -> (lin3x05_guard.contact (level (S n0))<=15*4^Z.of_nat (lin3e223_place.upperP (level (S n0))))%Z ->
 lin3ya3_z_xs4_stop.StopOK (S n0) z mm -> lin3ya8_z_xt2_prod.WalkG n0 mm R -> lin3ya6_parts.RootLawAgain n0 R -> lin3xt2_prod.gF R=lin3f27_link.FE ->
 regStep n0 z \/ ROWGAP2 (level (S n0)) \/ lin3xv6_cover.COUPLED_K3 (level (S n0)) \/ lin3xv6_cover.GAP_again_tall (level (S n0)).
Proof.
 intros Kz Z1 Rg M X St W L F. destruct (lin3xv6_use.step_again_or_rowgap n0 z mm R Kz Z1 Rg M X St W L F) as [S|[G|G]];
  [left;exact S|right;left;exact (gap_two _ z Kz Z1 G)|right;right;exact G].
Qed.

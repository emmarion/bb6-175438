(* lin3xv6_use (stage lin3xv6): THE COVER PLUGGED INTO lin3ya6_parts.product_B / product_again: any stop, any root part with a law of its own, and the level is outside ROWGAP -> the level step.  Nothing about the rows is left as a hypothesis. *)
From L3 Require lin3e671_law lin3e223_place lin3x05_guard lin3xt2_prod lin3ya3_z_xs4_stop lin3ya8_z_xt2_prod lin3ya6_parts lin3xv6_cover.
From Coq Require Import Arith Lia ZArith.
From L3 Require Import lin3e221_loop lin3ya1_cond.
Local Open Scope nat_scope.
Theorem step_or_rowgap n0 z mm R : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> lin3ya3_z_xs4_stop.StopOK (S n0) z mm -> lin3ya8_z_xt2_prod.WalkG n0 mm R -> lin3ya6_parts.RootLawB n0 R ->
 regStep n0 z \/ lin3xv6_cover.ROWGAP (level (S n0)).
Proof.
 intros Kz Z1 Rg St W L. destruct (lin3xv6_cover.rows_cover n0 z Kz Z1 Rg) as [(ws & E & Rw)|G];[left|right;exact G].
 exact (lin3ya6_parts.product_B n0 z mm R ws Kz St W L E (Rw _)).
Qed.
Theorem step_again_or_rowgap n0 z mm R : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> lin3e671_law.rootDate (level (S n0)) mod 4=3 -> (lin3x05_guard.contact (level (S n0))<=15*4^Z.of_nat (lin3e223_place.upperP (level (S n0))))%Z ->
 lin3ya3_z_xs4_stop.StopOK (S n0) z mm -> lin3ya8_z_xt2_prod.WalkG n0 mm R -> lin3ya6_parts.RootLawAgain n0 R -> lin3xt2_prod.gF R=lin3f27_link.FE ->
 regStep n0 z \/ lin3xv6_cover.ROWGAP (level (S n0)) \/ lin3xv6_cover.COUPLED_K3 (level (S n0)) \/ lin3xv6_cover.GAP_again_tall (level (S n0)).
Proof.
 intros Kz Z1 Rg M X St W L F. destruct (lin3xv6_cover.rows_cover_again n0 z Kz Z1 Rg M X) as [(ws & ws1 & E & Rw)|G];[left|right;exact G].
 rewrite <-F in Rw. exact (lin3ya6_parts.product_again n0 z mm R ws ws1 Kz St W L E Rw).
Qed.

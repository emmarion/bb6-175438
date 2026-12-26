(* lin3ya6_level6 (stage lin3ya6): THE PINCH AND FOLD LEVEL STEP WITH NO ROOT GAP.
     occ_three_again : C = 3 mod 4 and 15 A <= 352 X (A = 12 P + 16 + 4 contact, X = 4^P): the class again (law lin3xx6_cover.occ_threeE_B, walk lin3xv7_slot.three_walk);
     root_classes11  : every root is direct, or again with 15 A <= 352 X.  No third case (lin3xx6_cover.root_cover11 in the two classes, GAP_mid_one by lin3ya6_midroot.mid_direct);
     level_or_rows   : a pinch or fold level with a stop makes its step, or it is in ROWGAPL, or in one of the two gaps of the walk back through row two (C = 3 mod 4, 15 A <= 352 X).
   Level a variable, no cap, no width, no test.  Not a statement that the machine never halts. *)
From L3 Require lin3ya6_miss9 lin3xx6_cover lin3xv7_slot lin3ya6_k3 lin3xw8_cover lin3w22_mid lin3ya8_z_xt2_prod lin3xs4_roots lin3f27_link lin3xv5_cover.
From L3 Require lin3ya6_class lin3ya6_proot lin3ya6_lean lin3ya6_lcover lin3xv6_cover lin3x05_guard lin3e671_law lin3e223_place lin3e83_law.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e221_loop lin3ya1_cond lin3ya1_parts.
Local Open Scope nat_scope.
Local Notation k n0 := (level (S n0)).
Local Notation C n0 := (lin3e671_law.rootDate (k n0)).
Local Notation contact := lin3x05_guard.contact.
Local Notation X n0 := (4^Z.of_nat (lin3e223_place.upperP (k n0)))%Z.
Local Notation A n0 := (12*Z.of_nat (lin3e223_place.upperP (k n0))+16+4*contact (k n0))%Z.
Theorem occ_three_again n0 z : k n0=z+7 -> (64<=lin3e83_law.pK (k n0))%Z -> C n0 mod 4=3 -> (15*A n0<=352*X n0)%Z -> lin3ya6_proot.rootAgain n0 z.
Proof.
 intros Kz P64 M Hl mm St. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC.
 pose proof (lin3ya6_k3.three_price (k n0) K M Hl) as Pr.
 exists (lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.FE)). split;[reflexivity|]. split;[|exact (lin3xx6_cover.occ_threeE_B n0 K M Hl)].
 exact (lin3xv7_slot.three_walk n0 z mm Kz P64 BC M (proj2 (proj2 Pr)) Hl (lin3ya6_proot.vis n0 z mm St)).
Qed.
Theorem root_classes11 n0 z : k n0=z+7 -> (64<=lin3e83_law.pK (k n0))%Z ->
 lin3ya6_proot.rootDirect n0 z \/ (C n0 mod 4=3 /\ (15*A n0<=352*X n0)%Z /\ lin3ya6_proot.rootAgain n0 z).
Proof.
 intros Kz P64. destruct (lin3ya6_miss9.root_classes10 n0 z Kz P64) as [D|[(M & H & R)|(M & _ & H)]].
 - left. exact D.
 - right. split;[exact M|]. split;[|exact R]. pose proof (lin3w22_mid.upper_big (k n0) ltac:(lia)) as U. lia.
 - right. split;[exact M|]. split;[exact H|exact (occ_three_again n0 z Kz P64 M H)].
Qed.
Theorem level_or_rows n0 z : k n0=z+7 -> 1<=z -> k n0 mod 4=2 \/ k n0 mod 4=3 -> (64<=lin3e83_law.pK (k n0))%Z -> stopC n0 z ->
 regStep n0 z \/ lin3ya6_lcover.ROWGAPL (k n0) \/
 (C n0 mod 4=3 /\ (15*A n0<=352*X n0)%Z /\
  ((lin3xv6_cover.paid (k n0) 0 /\ lin3xv6_cover.GAP_again_tall (k n0)) \/ lin3ya6_lcover.GAP_again_lean (k n0))).
Proof.
 intros Kz Z1 Rg P64 (mm & St). destruct (root_classes11 n0 z Kz P64) as [D|(M & Hx & R0)].
 - destruct (lin3ya6_lcover.rows_coverL n0 z Kz Z1 Rg) as [(B & En & Rw)|G];[left|right;left;exact G].
   destruct (D mm St) as (R & Wk & La). exact (lin3ya6_lean.product_BL n0 z mm R B Kz St Wk La En (Rw _)).
 - pose proof (Z.pow_nonneg 4 (Z.of_nat (lin3e223_place.upperP (k n0))) ltac:(lia)) as X0.
   destruct (lin3ya6_lcover.rows_cover_againL n0 z Kz Z1 Rg M ltac:(lia)) as [(B & B1 & En & Rw)|[G|G]];[left|right;left;exact G|do 2 right;exact (conj M (conj Hx G))].
   destruct (R0 mm St) as (R & Ef & Wk & La). rewrite <-Ef in Rw. exact (lin3ya6_lean.product_againL n0 z mm R B B1 Kz St Wk La En Rw).
Qed.

(* lin3ya6_level3 (stage lin3ya6): A PINCH OR FOLD LEVEL FROM ITS STOP, leaning rows (lin3ya6_lcover) and the missing root at an odd date (lin3ya6_miss) in place.
     level_or_gap3 : the level step, or ROOTGAP6, or ROWGAPL, or (C = 3 mod 4, 4 contact <= 23 X) row two paid and tall with marker 0 gone, or row two leaning with marker 0 gone.
     gap3_in      : ROOTGAP6 is inside ROOTGAP; ROWGAPL is inside lin3xv6_cover.ROWGAP (the gaps of lin3ya6_level.level_or_gap).
   Level a variable, no cap, no width.  Not a statement that the machine never halts. *)
From L3 Require lin3ya6_class lin3ya6_proot lin3ya6_miss lin3ya6_lean lin3ya6_lcover lin3xv6_cover lin3xv9_cover lin3x05_guard lin3e671_law lin3e223_place lin3e83_law.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e221_loop lin3ya1_cond lin3ya1_parts.
Local Open Scope nat_scope.
Local Notation k n0 := (level (S n0)).
Local Notation C n0 := (lin3e671_law.rootDate (k n0)).
Local Notation contact := lin3x05_guard.contact.
Theorem level_or_gap3 n0 z : k n0=z+7 -> 1<=z -> k n0 mod 4=2 \/ k n0 mod 4=3 -> (64<=lin3e83_law.pK (k n0))%Z -> stopC n0 z ->
 regStep n0 z \/ lin3ya6_miss.ROOTGAP6 n0 \/ lin3ya6_lcover.ROWGAPL (k n0) \/
 (C n0 mod 4=3 /\ (4*contact (k n0)<=23*4^Z.of_nat (lin3e223_place.upperP (k n0)))%Z /\
  ((lin3xv6_cover.paid (k n0) 0 /\ lin3xv6_cover.GAP_again_tall (k n0)) \/ lin3ya6_lcover.GAP_again_lean (k n0))).
Proof.
 intros Kz Z1 Rg P64 (mm & St). destruct (lin3ya6_miss.root_classes6 n0 z Kz P64) as [D|[(M & X & A)|G]];[| |right;left;exact G].
 - destruct (lin3ya6_lcover.rows_coverL n0 z Kz Z1 Rg) as [(B & En & Rw)|G];[left|do 2 right;left;exact G].
   destruct (D mm St) as (R & Wk & La). exact (lin3ya6_lean.product_BL n0 z mm R B Kz St Wk La En (Rw _)).
 - pose proof (Z.pow_nonneg 4 (Z.of_nat (lin3e223_place.upperP (k n0))) ltac:(lia)) as X0.
   destruct (lin3ya6_lcover.rows_cover_againL n0 z Kz Z1 Rg M ltac:(lia)) as [(B & B1 & En & Rw)|[G|G]];[left|do 2 right;left;exact G|do 3 right;exact (conj M (conj X G))].
   destruct (A mm St) as (R & Ef & Wk & La). rewrite <-Ef in Rw. exact (lin3ya6_lean.product_againL n0 z mm R B B1 Kz St Wk La En Rw).
Qed.
Theorem rootgap_in n0 : lin3ya6_miss.ROOTGAP6 n0 -> lin3ya6_class.ROOTGAP n0.
Proof. intros [G|[(M & G)|[(M & G & _)|[(O & X & _)|G]]]];unfold lin3ya6_class.ROOTGAP;[left;exact G|right;left;exact (conj M (or_introl G))|right;left;exact (conj M (or_intror G))|do 2 right;left;exact (conj O X)|do 3 right;exact G]. Qed.
Theorem gap3_in n0 : (lin3ya6_miss.ROOTGAP6 n0 -> lin3ya6_class.ROOTGAP n0) /\ (lin3ya6_lcover.ROWGAPL (k n0) -> lin3xv6_cover.ROWGAP (k n0)).
Proof. exact (conj (rootgap_in n0) (lin3ya6_lcover.gapL_in (k n0))). Qed.
Print Assumptions level_or_gap3.

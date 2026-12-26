(* lin3ze2_short, by hand (stage lin3ze2): THE CHILD READS EVERY UNPAID ROW ONE SHORT OF ITS DEADLINE: lin3ya4_short0.ShortTarget.
   Cases: over AP, and the strips (lin3ze3_rows.short_split);  odd, spent, carry, cell at price <= AP (lin3ze2_rows).   Every level k >= 9, k mod 4 = 0; no cap, no width, no test.   This is a statement about the child's reading of rows, not that the machine never halts. *)
From L3 Require lin3ze2_rows lin3ze3_rows lin3ya4_short0 lin3xz1_rows.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3xv6_kind.
Local Open Scope nat_scope.
Theorem short_read k j : 9<=k -> 1<=j -> j+5<=k -> S (lin3xu0_row.rU k j)=lin3xu0_row.rM k j -> (price k j<rowToll k j)%Z -> lin3ya4_short0.ShortRead k j.
Proof.
 intros K9 J1 J5 Jm Un. assert (K:7<=k) by lia.
 destruct (lin3ze3_rows.short_split k j K J5 J1 Jm Un) as [Y|(Cap & [Od|[(M & Ch)|(_ & _ & M & [Ch|(Lo & Hi)])]])].
 - exact Y.
 - exact (lin3ze2_rows.short_odd k j K J5 J1 Jm Cap Od).
 - exact (lin3ze2_rows.short_spent k j K J5 J1 Jm Cap M Ch).
 - exact (lin3ze2_rows.short_carry k j K9 J5 J1 Jm Cap M Ch).
 - exact (lin3ze2_rows.short_cell k j K9 J5 J1 Jm Cap M Lo Hi).
Qed.
Theorem short_target : lin3ya4_short0.ShortTarget.
Proof. intros k j K9 _ J3 J5 Jm Un. apply (short_read k j K9);[lia|exact J5|exact Jm|exact Un]. Qed.

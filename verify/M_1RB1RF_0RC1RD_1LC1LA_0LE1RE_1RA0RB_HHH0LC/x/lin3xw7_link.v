(* lin3xw7_link (stage lin3xw7): TWO EXACT IMPLICATIONS BETWEEN NEIGHBOUR ROWS' NATURAL DATES, from lin3exv_edge.four_between.
   down_safe : row j+1 under its ceiling at date u  ->  row j under its ceiling at date 4(u+3)   (natural dates: N_j >= 4 N_(j+1) + 9 at least)
   up_over   : row j over its ceiling at date U >= 12 ->  row j+1 over its ceiling at thirdLength U  (the performance engineer's L5:
               a row's natural date is never above the deadline the row below sets; a tie is exact).
   Both are integer statements with the ceiling dM; no window, no test. *)
From L3 Require lin3xu0_row lin3exv_edge lin3exv_law lin3w11_rows lin3w11_mass lin3e573_order lin3e570_row lin3e586_gain lin3e565_tail lin3e41_tow lin3e38_lvl lin3e20_zone lin3xv6_kind lin3e40_w4 lin3e39_inst.
From Coq Require Import Arith ZArith Lia.
Local Open Scope Z_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation dM := lin3e41_tow.dM.
Local Notation dP := lin3e41_tow.dP.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Ltac dv := first [lia|(apply Nat.div_le_upper_bound;lia)|(apply Nat.Div0.div_le_mono;lia)].

Lemma cap_nn k j : (7<=k)%nat -> (j+4<=k)%nat -> 0<=lin3e573_order.capital (rD k j) (rR k j).
Proof.
 intros K J. pose proof (lin3xu0_row.row_is k j K J) as R. unfold lin3e573_order.capital. rewrite (proj2 (proj2 (proj2 (proj2 R)))).
 exact (Z.lt_le_incl _ _ (lin3w11_mass.massR_pos k j ltac:(lia))).
Qed.
(* marker 0 is the smallest value at a date; the price uses u/2 markers *)
Lemma zero_le k j u : (7<=k)%nat -> (j+4<=k)%nat -> valueAt (rD k j) (rR k j) u 0<=rowPrice (rD k j) (rR k j) u.
Proof.
 intros K J. change (rowPrice (rD k j) (rR k j) u) with (valueAt (rD k j) (rR k j) u (u/2)).
 apply lin3e573_order.mark_order;[exact (proj1 (lin3xu0_row.row_is k j K J))|exact (cap_nn k j K J)|dv..].
Qed.
Lemma price_mono k j u v : (7<=k)%nat -> (j+4<=k)%nat -> (u<=v)%nat -> rowPrice (rD k j) (rR k j) u<=rowPrice (rD k j) (rR k j) v.
Proof.
 intros K J U. change (rowPrice (rD k j) (rR k j) u) with (valueAt (rD k j) (rR k j) u (u/2)). change (rowPrice (rD k j) (rR k j) v) with (valueAt (rD k j) (rR k j) v (v/2)).
 apply lin3e573_order.mark_order;[exact (proj1 (lin3xu0_row.row_is k j K J))|exact (cap_nn k j K J)|dv..].
Qed.

(* the scales: X = 4^P of row j, the next row's top is 65536 X^4; m = mm (lamT (j+1)) is at least 2^41 *)
Lemma scales k j : (7<=k)%nat -> (S j+4<=k)%nat ->
 let X:=4^Z.of_nat (lin3e38_lvl.PL k (S (S j))) in
 4*dM (rD k (S j))<=65536*X^4 /\ X-(12*Z.of_nat (dP (rD k j))+16)-3<=4*dM (rD k j) /\ 4*dM (rD k j)<=X /\ 24*Z.of_nat (dP (rD k j))+64<=X /\ 2^41<=lin3exv_law.mm (lin3e39_inst.lamT (S j)) /\ 1<=X.
Proof.
 intros K J X. pose proof (lin3xu0_row.row_money k (S j) K) as M1. rewrite (lin3xu0_row.row_size k (S j) K J) in M1.
 change (lin3e38_lvl.PL k (S (S (S j)))) with (lin3e20_zone.Pnx (lin3e38_lvl.PL k (S (S j)))) in M1. unfold lin3e20_zone.Pnx in M1.
 replace (4^Z.of_nat (4*lin3e38_lvl.PL k (S (S j))+8)) with (65536*X^4) in M1
   by (unfold X;rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia;set (p:=Z.of_nat (lin3e38_lvl.PL k (S (S j))));
       replace (Z.of_nat 4*p) with (p*4) by lia;rewrite Z.pow_mul_r by lia;change (4^Z.of_nat 8) with 65536;ring).
 pose proof (lin3xu0_row.row_ceiling k j K) as C. pose proof (lin3xu0_row.row_size k j K ltac:(lia)) as Sz. pose proof (lin3xu0_row.row_wide k j K ltac:(lia)) as W.
 pose proof (lin3xv6_kind.tops _ W) as T. rewrite Sz in T,C|-*. fold X in T. unfold lin3e586_gain.ceiling in C. fold X in C.
 pose proof (Z.mul_div_le (X-(12*Z.of_nat (lin3e38_lvl.PL k (S (S j)))+16)) 4 ltac:(lia)) as D1.
 pose proof (Z.mod_pos_bound (X-(12*Z.of_nat (lin3e38_lvl.PL k (S (S j)))+16)) 4 ltac:(lia)) as D2.
 pose proof (Z.div_mod (X-(12*Z.of_nat (lin3e38_lvl.PL k (S (S j)))+16)) 4 ltac:(lia)) as D3.
 pose proof (proj1 (lin3exv_law.mm_big _ (lin3w11_mass.lam_big (S j)))) as Mb.
 split;[exact M1|]. split;[lia|]. split;[lia|]. split;[exact T|]. split;[exact Mb|]. unfold X. apply (Z.pow_le_mono_r 4 0);lia.
Qed.

Theorem down_safe k j u : (7<=k)%nat -> (S j+4<=k)%nat ->
 rowPrice (rD k (S j)) (rR k (S j)) u<=dM (rD k (S j)) -> rowPrice (rD k j) (rR k j) (4*(u+3))<=dM (rD k j).
Proof.
 intros K J H. pose proof (lin3exv_edge.row_linked k j _ _ _ _ (u+3) K (lin3xu0_row.row_is k j K ltac:(lia)) (lin3xu0_row.row_is k (S j) K J) ltac:(lia)) as Lk.
 destruct (lin3exv_edge.four_between k (S j) _ _ K Lk) as [F _]. replace (u+3-3)%nat with u in F by lia.
 change (rowPrice (rD k j) (rR k j) (4*(u+3))) with (valueAt (rD k j) (rR k j) (4*(u+3)) (4*(u+3)/2)). replace (4*(u+3)/2)%nat with (2*(u+3))%nat by (apply Nat.div_unique with 0%nat;lia).
 pose proof (zero_le k (S j) u K J) as Z0. destruct (scales k j K J) as (M1 & M2 & M3 & T & Mb & X1).
 set (X:=4^Z.of_nat (lin3e38_lvl.PL k (S (S j)))) in *. set (m:=lin3exv_law.mm (lin3e39_inst.lamT (S j))) in *.
 set (x:=valueAt (rD k j) (rR k j) (4*(u+3)) (2*(u+3))) in *. set (x':=valueAt (rD k (S j)) (rR k (S j)) u 0) in *.
 set (P:=Z.of_nat (dP (rD k j))) in *. set (y:=dM (rD k (S j))) in *. clearbody X m x x' P y.
 assert (A:x'+65*X<=16384*X^4+65*X) by lia.
 assert (B:m*(x'+65*X)<=m*(16384*X^4+65*X)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (X4:X<=X^3) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;lia).
 destruct (Z_le_gt_dec (8*x) X) as [G|G];[lia|exfalso].
 assert (C:(m-2)*(262144*X^3)*X<(m-2)*(262144*X^3)*(8*x)) by (apply Z.mul_lt_mono_pos_l;[nia|lia]).
 replace (X^4) with (X^3*X) in B by ring. assert (D:65*X<=X^3*X) by nia. nia.
Qed.

Theorem up_over k j U : (7<=k)%nat -> (S j+4<=k)%nat -> (12<=U)%nat ->
 dM (rD k j)<rowPrice (rD k j) (rR k j) U -> dM (rD k (S j))<rowPrice (rD k (S j)) (rR k (S j)) (thirdLength U).
Proof.
 intros K J U12 H. set (t:=((U+3)/4)%nat).
 assert (Tq:(U<=4*t /\ 3<=t /\ thirdLength U=t-3)%nat).
 { pose proof (Nat.div_mod (U+3) 4 ltac:(lia)) as E. pose proof (Nat.mod_upper_bound (U+3) 4 ltac:(lia)). fold t in E. unfold thirdLength.
   assert (((U-9)/4)%nat=(t-3)%nat) by (symmetry;apply Nat.div_unique with ((U+3) mod 4)%nat;lia). lia. }
 destruct Tq as (Ut & T3 & Et). rewrite Et.
 pose proof (lin3exv_edge.row_linked k j _ _ _ _ t K (lin3xu0_row.row_is k j K ltac:(lia)) (lin3xu0_row.row_is k (S j) K J) T3) as Lk.
 destruct (lin3exv_edge.four_between k (S j) _ _ K Lk) as [F _].
 pose proof (price_mono k j U (4*t) K ltac:(lia) Ut) as Pm.
 change (rowPrice (rD k j) (rR k j) (4*t)) with (valueAt (rD k j) (rR k j) (4*t) (4*t/2)) in Pm. replace (4*t/2)%nat with (2*t)%nat in Pm by (apply Nat.div_unique with 0%nat;lia).
 pose proof (zero_le k (S j) (t-3) K J) as Z0. destruct (scales k j K J) as (M1 & M2 & M3 & T & Mb & X1).
 set (X:=4^Z.of_nat (lin3e38_lvl.PL k (S (S j)))) in *. set (m:=lin3exv_law.mm (lin3e39_inst.lamT (S j))) in *.
 set (x:=valueAt (rD k j) (rR k j) (4*t) (2*t)) in *. set (x':=valueAt (rD k (S j)) (rR k (S j)) (t-3) 0) in *.
 set (p:=rowPrice (rD k (S j)) (rR k (S j)) (t-3)) in *. set (P:=Z.of_nat (dP (rD k j))) in *. set (y:=dM (rD k (S j))) in *.
 set (w:=dM (rD k j)) in *. set (q:=rowPrice (rD k j) (rR k j) U) in *. clearbody X m x x' p P y w q.
 assert (G:X<=8*x) by lia.
 assert (X4:X<=X^3) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;lia).
 assert (C:(m-2)*(262144*X^3)*X<=(m-2)*(262144*X^3)*(8*x)) by (apply Z.mul_le_mono_nonneg_l;[nia|lia]).
 destruct (Z_lt_le_dec y p) as [L|L];[exact L|exfalso].
 assert (B:m*(x'+65*X)<=m*(16384*X^4+65*X)) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (X^4) with (X^3*X) in B by ring. assert (D:65*X<=X^3*X) by nia. nia.
Qed.

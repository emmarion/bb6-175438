(* A visit whose price is on a strip, with its markers and gap, and how the slot it leaves is read. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require margin_range price_register register_jump register_residue register_state row_after_cut rung_need size_costs strip_head strip_search
 level_kind.
From L3 Require Import row_visit strip_drop visit_step.

Module strip_visit_numbers.
Import register_jump size_costs price_register register_residue register_state strip_head strip_search strip_table strip_drop row_visit.
Local Open Scope Z_scope.
Local Opaque KR LpN.
(* What the shorter child of a fall on strip j brings, for every stopping size n: a fee pays 256 X^2 on strip 0 and 64 X^2 on the others.
   Its token is then in range, and its last digit is 0. *)
Theorem strip_value P h x j ws n T v : RegSz P -> (h+j<P)%nat -> onStrip P j x -> fell P h j x ws n T v -> let E:=shortE n T in
 15*E=32*(p4 P*(8*p4 P-15*(lowStart P x+raise P j)))-76 /\ 2*p4 P<=E /\ E<=256*(p4 P*p4 P) /\ ((1<=j)%nat -> E<=64*(p4 P*p4 P)).
Proof.
 intros R J [Lo Up] (_ & (_ & C & _) & _) E. pose proof (strip_merge.even_value _ _ _ _ _ C) as V. fold E in V. split;[exact V|].
 rewrite (raise_last j P) in Up by lia. pose proof (A_big P R) as B.
 set (d:=8*p4 P-15*(lowStart P x+raise P j)) in *. assert (D:forall i,(i<=j)%nat -> d<=30*p4 (S (P-i))) by (intros i I;pose proof (compare_p4 (S (P-j)) (S (P-i)) ltac:(lia));unfold d;lia).
 assert (D0:1<=d) by (unfold d;lia). pose proof (D 0%nat ltac:(lia)) as D1. rewrite Nat.sub_0_r,fourS in D1.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 P) ltac:(lia) D0). pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 P) ltac:(lia) D1).
 split;[lia|]. split;[lia|]. intro J1. specialize (D 1%nat J1). replace (S (P-1)) with P in D by lia. pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 P) ltac:(lia) D). lia.
Qed.
Theorem strip_token P n T : RegSz P -> (1<=n<=P)%nat -> T<0 -> T mod 4=0 -> 2*p4 P<=shortE n T<=256*(p4 P*p4 P) ->
 rN (Z.to_N (shortToken n T-2))=0%nat /\ margin_range.ranged (Pnx P) (Z.to_N (shortToken n T-2)).
Proof.
 intros R N T0 T4 E. pose proof (strip_merge.even_form n T) as F. pose proof (strip_merge.even_mod n T) as E4. pose proof (strip_merge.token_form n T) as Tk.
 pose proof (A_big P R) as B. pose proof (row_after_cut.next_square P) as Sq. pose proof (four_pos n) as S0. pose proof (compare_p4 n P (proj2 N)) as Le.
 assert (Tl:1*(-T)<=p4 n*(-T)) by (apply Z.mul_le_mono_nonneg_r;lia). pose proof (Z.square_nonneg (p4 n)) as S2.
 assert (X2:1000000*p4 P<=p4 P*p4 P) by (apply Z.mul_le_mono_nonneg_r;lia). assert (X4:1*(p4 P*p4 P)<=p4 P*p4 P*(p4 P*p4 P)) by (apply Z.mul_le_mono_nonneg_r;clear - X2 B;lia).
 assert (Tb:p4 P+2<=shortToken n T<=270*(p4 P*p4 P)) by (clear - Tk F Tl S2 Le S0 T0 E X2 B;lia).
 split;[|unfold margin_range.ranged;rewrite Sq;clear - Tb X2 X4 B;lia]. unfold rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by (clear - Tb B;lia). clear - Tk E4 T4. lia.
Qed.
End strip_visit_numbers.

Module strip_visit.
Import visit_step price_register register_state register_residue row_visit.
Local Open Scope Z_scope.
Local Opaque KR.
(* The short word either fits and leaves its last digit r, or it descends to a rung with enough room (slot_rest.rest_stands). *)
Definition room_side b P p (g:N) r : Prop :=
  let n:=rung_need.needB b p in
  margin_range.ranged (Pnx P) (g-n) /\ rN (g-n)=r.
Definition rungB b P (g:N) : Prop := exists w, rung_need.holdsB b (2*P+2) w g.
Local Open Scope nat_scope.
(* The head digit of a register: 0 on the child, 1 on every other level. *)
Definition head (c:bool) := if c then 1 else 0.
End strip_visit.

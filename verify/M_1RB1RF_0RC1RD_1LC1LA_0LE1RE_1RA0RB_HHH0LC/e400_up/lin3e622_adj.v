From L3 Require lin3e508_dist lin3e580_digit lin3e581_range lin3e584_row lin3e591_adjust lin3e591_affine lin3e591_orbit lin3e591_price lin3e592_base lin3e592_last lin3e592_limit lin3e592_size lin3e592_space lin3e93_sweep.
From Coq Require Import NArith ZArith Arith Lia List.
From L3 Require Import lin3e508_dist lin3e584_row lin3e591_orbit lin3e591_price lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT p4.
From L3 Require Import lin3e592_size lin3e592_base lin3e592_limit lin3e591_affine lin3e591_adjust lin3e581_range lin3e592_space lin3e580_digit lin3e592_last lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Definition adjacent z u :=
 markFactor z u (u/2)+4*markFactor z (S u) (S u/2).
Definition adjacentHit k z u :=
 lastShift k z u+4*lastShift k z (S u)+19.
Theorem adjacent_div z u : (p4 (lock z u)|adjacent z u).
Proof.
 unfold adjacent. apply Z.divide_add_r;[|apply Z.divide_mul_r].
 - exact (Z.divide_trans _ _ _ (quad_div _ _ (lock_le z u u ltac:(lia))) (mark_div z _ _ (le_n _))).
 - exact (Z.divide_trans _ _ _ (quad_div _ _ (lock_le z u (S u) ltac:(lia))) (mark_div z _ _ (le_n _))).
Qed.
Lemma adjacent_size z u : 1<=adjacent z u<=p4 (envelope z u).
Proof.
 pose proof (mark_size z u (u/2) ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)).
 pose proof (mark_size z (S u) (S u/2) ltac:(pose proof (Nat.Div0.mul_div_le (S u) 2);lia)).
 pose proof (quad_le _ _ (width_le z u (S (S u)) ltac:(lia))).
 pose proof (quad_le _ _ (width_le z (S u) (S (S u)) ltac:(lia))).
 unfold adjacent,envelope. rewrite quad_plus. change (p4 2) with 16. lia.
Qed.
Lemma adjacent_shape k z u :
 15*(adjacentHit k z u-bill k (rowIndex z))=adjacent z u*impulse k.
Proof.
 unfold adjacentHit,lastShift,bill,adjacent.
 rewrite Z.mul_add_distr_r,<-Z.mul_assoc.
 rewrite <-!marker_shape. ring.
Qed.
Lemma adjacent_size_hit k z u :
 let i:=rowIndex z in let h:=testWidth k z u in
 (lock z u<=k)%nat ->
 4*Z.of_nat (childN k i)+7<=adjacentHit k z u /\
 8*adjacentHit k z u<p4 (S h).
Proof.
 intros i h H. pose proof (base_room z u).
 destruct (width_margin k z u H) as (_ & _ & T & B).
 pose proof (correction_size k z u _ (adjacent_size z u)) as [D U].
 pose proof (adjacent_shape k z u) as E. pose proof (bill_lower k i ltac:(lia)) as L.
 unfold bill in L,E. fold h i in B,E,U,T. rewrite quad_step. lia.
Qed.
Theorem adjacent_affine k z u :
 (1<=k)%nat ->
 let f:=adjacent z u in let i:=rowIndex z in
 15*adjacentHit k z u=(5*constantPart i+285+87*f)+p4 k*(5*basePart i+30*f).
Proof.
 intro K. unfold adjacentHit,lastShift,adjacent. cbv zeta.
 assert (E:forall v:Z,15*(4*v)=4*(15*v)) by (intro;ring).
 rewrite !Z.mul_add_distr_l,E,!corrected_affine by exact K.
 unfold lowTerm,highTerm. ring.
Qed.
Lemma adjacent_suffix k z u :
 let x:=adjacentHit k z u in x mod 64=43 \/ x mod 64=11.
Proof.
 intro x. pose proof (base_room z u) as B.
 rewrite (shifted_last x _ _ (lock z u) ltac:(lia)
   (Z.divide_mul_l _ _ _ (adjacent_div z u)) (adjacent_shape k z u)).
 unfold bill. rewrite target_digit. destruct z;[left|right];reflexivity.
Qed.

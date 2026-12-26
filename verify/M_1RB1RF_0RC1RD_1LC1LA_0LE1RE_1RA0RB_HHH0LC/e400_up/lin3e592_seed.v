From L3 Require lin3e267_law lin3e269_high lin3e269_low lin3e269_suffix lin3e35_mwin lin3e581_low lin3e581_words lin3e584_row lin3e591_adjust lin3e591_affine lin3e591_hit lin3e591_price lin3e592_base lin3e592_bounds lin3e592_limit lin3e592_size lin3e592_word lin3e93_sweep lin3e9_inv lin3r20_jumpc lin3s7_blk.
From Coq Require Import ZArith Arith Lia List.
From L3 Require Import lin3e584_row lin3e591_price lin3e591_hit lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT p4.
From L3 Require Import lin3e592_size lin3e592_base lin3e592_limit lin3s7_blk lin3r20_jumpc lin3e591_affine lin3e592_bounds lin3e267_law lin3e9_inv lin3e592_word lin3e591_adjust lin3e581_low lin3e581_words lin3e269_low lin3e269_high lin3e269_suffix lin3e35_mwin lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma seed_marker k i y q : (8<=k)%nat -> (3<=i)%nat ->
 Z.of_N y=1*target k i+0+q*mZ (seedWidth i) ->
 okW (lowW y (seedWidth i)).
Proof.
 intros K I0 E.
 assert (C:forall j,(1<=j<=seedWidth i)%nat -> clearance (Z.of_N y) j).
 { intros j J. rewrite E. destruct (width_div j (seedWidth i) ltac:(lia)) as [b B].
   intros n H. rewrite B,Z.mul_assoc in H |- *.
   pose proof (all_clear k i 1 0 j ltac:(lia) I0 (or_introl (conj eq_refl eq_refl))
    ltac:(unfold seedWidth in J;lia) (n-q*b)).
   rewrite Z.mul_sub_distr_r in H0. lia. }
 destruct (safe_word y _ C) as (s & R & _).
 apply okb_ok. eapply okS_okb. rewrite ordinary_tests by apply NF_lowW. exact R.
Qed.
Theorem marker_ok k z u j y :
 (3<=rowIndex z)%nat -> (j<=u/2)%nat -> (lock z u<=k)%nat ->
 Z.of_N y=corrected k z u j -> okW (lowW y (testWidth k z u)).
Proof.
 intros I0 J H E. pose proof (base_room z u) as D.
 pose proof (factor_size z u j ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)) as F.
 apply (credit_full y z u k 1 0 (markFactor z u j) H).
 - unfold smallShift. split;[lia|]. split;[lia|intros [v V];lia].
 - split;[exact (mark_div z u j J)|lia].
 - exists (highTerm z (markFactor z u j)). unfold seedValue. rewrite E,corrected_affine by lia.
   unfold lowTerm. ring.
 - intros q Q. exact (seed_marker k _ y q ltac:(lia) I0 Q).
Qed.
Lemma child_word k z u y a d b q :
 let h:=testWidth k z u in
 (lock z u<=k)%nat -> companion a d -> -2<=b<=1 -> a=5*b ->
 Z.of_N y=b*correctedHit k z u+(d-19*b)+q*mZ h ->
 okW (lowW y h).
Proof.
 intros h H C B A E. pose proof (base_room z u) as D.
 apply (credit_full y z u k a d (b*pairFactor z u) H).
 - unfold smallShift. destruct C as [[-> ->]|[[-> ->]|[-> ->]]];
    (split;[lia|split;[lia|intros [v V];lia]]).
 - split;[apply Z.divide_mul_r,pair_div|pose proof (pair_size z u);nia].
 - assert (L:(k<=S h)%nat) by (unfold h,testWidth;lia).
   destruct (quad_div _ _ L) as [w W]. rewrite (p4_eq (S h)) in W. fold (mZ h) in W.
   exists (b*(5*basePart (rowIndex z)+30*pairFactor z u)+15*q*w).
   pose proof (corrected_hit_affine k z u ltac:(lia)) as G.
   rewrite E,W,A. unfold seedValue.
   replace (15*(b*correctedHit k z u+(d-19*b)+q*(w*p4 k))) with
    (b*(15*correctedHit k z u)+15*(d-19*b)+15*q*(w*p4 k)) by ring.
   rewrite G. ring.
 - intros r R. exact (shifted_clear a d k (rowIndex z) y (seedWidth (rowIndex z)) r ltac:(lia) ltac:(unfold rowIndex;lia)
    C ltac:(unfold seedWidth;lia) R).
Qed.

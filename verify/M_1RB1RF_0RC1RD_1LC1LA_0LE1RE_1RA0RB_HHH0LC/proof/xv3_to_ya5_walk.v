(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e15_to_e17_bval e221_to_e308_gate e702_to_xd9_head e774_to_e775_base e774_to_xu9_res exi_to_xx3_fit f80_to_xv9_deep.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3xv3_price.
(* The only large payment is at the original height with no marker dropped. *)
Import lin3e775_seed lin3e774_residue lin3xu2_seed lin3xu9_mark lin3xu2_core.
Local Notation scale := lin3e774_residue.scale.
(* Either the scale lost a factor of four, or the last marker
   made the starting price at least -2 X. Both give the same bound. *)
Lemma small_or_top P x j ws q n T v :
 (j<=P)%nat -> onStrip P j x -> fallsTo P j x ws q n T v -> -T<=8*scale P ->
 -(scale n*T)<=2*(scale P*scale P) \/
 (j=0%nat /\ n=P /\ q=P /\ T=lowStart P x).
Proof.
 intros J [_ Slope] (_ & _ & _ & N & Sum & _ & Eq) T8.
 pose proof (scale_pos n) as Np. pose proof (scale_pos P) as Xp.
 destruct (Nat.eq_dec n P) as [->|L].
 - pose proof (Eq eq_refl) as A.
   destruct j as [|i];[right;cbn [raise] in A;repeat split;lia|left].
   rewrite (raise_last (S i) P),Z.add_assoc in Slope by lia.
   replace (S (P-S i)) with (P-i)%nat in Slope by lia.
   pose proof (scale_mono (P-i) P ltac:(lia)).
   rewrite <-Z.mul_opp_r. replace (2*(scale P*scale P)) with (scale P*(2*scale P)) by ring.
   apply Z.mul_le_mono_nonneg_l;lia.
 - left. pose proof (scale_mono (S n) P ltac:(lia)) as M. rewrite scaleS in M.
   assert (A:scale n*(-T)<=scale n*(8*scale P)) by (apply Z.mul_le_mono_nonneg_l;lia).
   assert (B:4*scale n*(2*scale P)<=scale P*(2*scale P)) by (apply Z.mul_le_mono_nonneg_r;lia).
   rewrite Z.mul_opp_r in A. lia.
Qed.
End lin3xv3_price.

Module lin3ya5_price.
(* The shorter child's word paid from one side, for any gap w behind the merge.  X = 4^PK.
   The register reads the frozen word from K1 (b = true, need bneedG) or from KE (b = false, need bnE, four times as much).
   word_paid : a wide enough gap w pays the walk and the word as a row does (lin3xu3_num.pays, lin3xx3_fit.paid_side). *)
Import lin3e774_residue lin3e775_walk lin3xu9_mark lin3e223_place lin3e35_kap lin3e17_law.
Local Notation scale := lin3e774_residue.scale.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation p4_eq := lin3e93_sweep.p4_eq.
(* Both sides pay the same bill with their own value of needB. *)
Definition wordPriceB ka b p (rest:nat) : Prop := lin3xw8b_num.room_side b (PK ka) p (N.of_nat rest) 3.
Local Open Scope nat_scope.
(* A level reads its trains and words above the floor 4^(P0K k). *)
Lemma level_floor k : 3<=k -> lin3xx3_fit.floorOK (PK k) (P0K k).
Proof.
 intro K. pose proof (lK_4 k ltac:(lia)) as L. pose proof (N.pow_le_mono_r 4 3 (N.of_nat k) ltac:(lia) ltac:(lia)) as M. change (4^3)%N with 64%N in M.
 assert (P:N.to_nat 255<=P0K k) by (unfold P0K;lia). assert (H:PK k/2=S (P0K k)) by (unfold PK;replace (2*P0K k+2) with (S (P0K k)*2) by lia;apply Nat.div_mul;lia).
 pose proof (lin3xw8b_num.F_half (PK k) ltac:(unfold PK;lia)) as F. rewrite H,lin3e93_sweep.fourS in F. pose proof (lin3e93_sweep.four_pos (P0K k)).
 unfold lin3xx3_fit.floorOK. rewrite H. unfold PK at 1. lia.
Qed.
Local Close Scope nat_scope.
(* After taking out the variable term -32*4^n*T, at most 192 X^2
   cells pay for both the train and the longest possible frozen word.
   When the variable term is at most 64 X^2, a gap of 256 X^2 suffices. *)
Theorem word_paid k b q n T (w:nat) : let P:=PK k in let X:=scale P in let c:=shortCost q n T in
 (3<=k)%nat -> (q+n<=P+P)%nat -> (n<=P)%nat -> T<=0 -> 1000000<=X ->
 192*(X*X)-32*(scale n*T)<=Z.of_nat w<=40*p4 (upperP k) -> Z.of_nat w mod 4=3 ->
 c<=Z.of_nat w-4 /\ wordPriceB k b (q+n+2) (Z.to_nat (Z.of_nat w-4-c)).
Proof.
 intros P X c K N Nn T0 XB W W4.
 assert (Pay:lin3xu3_num.pays P n T (N.of_nat w) 3).
 { split;[rewrite nat_N_Z;exact W4|]. rewrite nat_N_Z,p4_eq. fold (scale P). fold X.
   pose proof (lin3xh4_merge.even_form n T) as E. pose proof (scale_mono n P Nn) as M. pose proof (scale_pos n) as H. fold X in M.
   assert (A:scale n*scale n<=X*X) by (apply Z.mul_le_mono_nonneg;lia).
   assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
   pose proof (LpN_Z (2*P+2)) as L. fold (scale (S (2*P+2))) in L. replace (S (2*P+2)) with (3+(P+P))%nat in L by lia.
   rewrite !scale_add in L. change (scale 3) with 64 in L. fold X in L. lia. }
 assert (U:Z.of_N (N.of_nat w)<=64*p4 (upperP k)) by (pose proof (lin3e93_sweep.four_pos (upperP k));lia).
 pose proof (lin3xx3_fit.paid_side b P (P0K k) q n T (N.of_nat w) 3 (level_floor k K) ltac:(lia) T0 U Pay) as Fit. cbv zeta in Fit. rewrite nat_N_Z in Fit. fold c in Fit.
 assert (C:c<=Z.of_nat w-4).
 { apply Z.nlt_ge. intro H. replace (Z.to_N (Z.of_nat w-4-c)) with 0%N in Fit by (clear - H;lia). discriminate (proj1 (proj2 Fit)). }
 split;[exact C|]. unfold wordPriceB. replace (N.of_nat (Z.to_nat (Z.of_nat w-4-c))) with (Z.to_N (Z.of_nat w-4-c)) by (clear;lia). exact Fit.
Qed.
End lin3ya5_price.

From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e259_block lin3e224_class lin3e83_law lin3e308_window lin3e134_tok lin3e221_blocks lin3e221_full lin3e223_cycle lin3e92_inv lin3e308_gate lin3e308_factor lin3e308_narrow lin3e308_test lin3e308_clock.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cap_positive : (0<2^pK 5)%Z.
Proof. apply Z.pow_pos_nonneg;[lia|rewrite five_clock;lia]. Qed.
Local Open Scope Z_scope.
Lemma bad_meter a x y : 0<a -> 4*a<=15*256*1021*x ->
 x<=y -> 160*1021*256*1021*y<a -> False.
Proof. lia. Qed.
Lemma good_meter a x y z : 0<a -> 160*1021*x<a ->
 x=68317413376*y -> z<=y -> 160*1021*256*1021*z<a.
Proof. lia. Qed.
Lemma pair_stop a x (P:Prop) : 0<a -> 160*1021*x<a -> 4*a<=15*256*1021*x ->
 160*x<a /\ 160*(1021*x)<a /\ 4*a<=15*(256*1021*x) /\ ~(P /\ 5*(256*1021*x)<a).
Proof. lia. Qed.
Local Open Scope nat_scope.
Local Opaque pK meter.
Theorem five_gates Q :
 gates 5 (indexAt 8 Q) (waitingAt 8 Q) <-> Q<=202.
Proof.
 rewrite gates_test by (try apply five_exp;lia).
 change ((160*1021*256*1021*meter 5 8 Q<2^pK 5)%Z <-> Q<=202).
 destruct narrow_band as [B C].
 pose proof cap_positive.
 split.
 - intro L. destruct (le_dec 203 Q) as [l|l];[|clear -l;lia].
   exact (False_rect _ (bad_meter _ _ _ cap_positive C (five_rise 203 Q l) L)).
 - intro L. pose proof (five_rise Q 202 L) as R.
   assert (E:meter 5 8 203 = (68317413376*meter 5 8 202)%Z).
   { exact (meter_step 5 8 202 ltac:(clear;lia) ltac:(clear;lia) (five_exp _)). }
   exact (good_meter _ _ _ _ cap_positive B E R).
Qed.
Theorem five_first_miss :
 let i:=indexAt 8 203 in let t:=waitingAt 8 203 in
 mergeOK 5 i t /\ mergeOK 5 (i+2) (S t) /\
 (tokJ 5 (i+4) (2+S t)<=14)%Z /\ ~enables 5 (i+4) (S t).
Proof.
 intros i t. assert (K:3<=5) by lia.
 assert (E:largeExp 5 i t) by apply five_exp.
 pose proof (four_valid _ _ _ E) as V.
 destruct (four_amounts _ _ _ K E) as (X & Y & _).
 rewrite !merge_amount by (try exact K;apply V;clear;lia).
 rewrite X.
 assert (F:expOK (i+4) (2+S t)) by (apply (valOKh_exp 5 K);apply V;clear;lia).
 rewrite (full_Y 5 K (i+4) (2+S t) ltac:(clear;lia) F).
 unfold enables. rewrite (cross_Y 5 K (i+4) (2+S t) ltac:(clear;lia) F).
 fold (amount 5 (i+4) (S t)). rewrite Y.
 exact (pair_stop _ _ _ cap_positive (proj1 narrow_band) (proj2 narrow_band)).
Qed.

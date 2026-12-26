From L3 Require lin3e221_next lin3e223_cycle lin3e224_class lin3e224_guard lin3e224_margin lin3e257_measured lin3e259_block lin3e259_index lin3e263_age lin3e290_peak lin3e308_clock lin3e308_five lin3e308_window lin3e309_cost lin3e309_link lin3e309_numbers lin3e38_fin.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e224_class lin3e224_guard lin3e38_fin lin3e259_block lin3e308_clock lin3e308_window lin3e308_five lin3e224_margin lin3e221_next lin3e259_index lin3e309_numbers lin3e257_measured lin3e263_age lin3e290_peak lin3e309_cost lin3e309_link lin3e223_cycle.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma guard_positive ka A Q : let i:=indexAt A Q in let t:=waitingAt A Q in 3<=ka -> gates ka i t -> margin ka i t ->
 largeExp ka i t -> (0<=currentR ka A Q)%Z.
Proof.
 intros i t K G M E. apply Z.le_trans with (lo2K ka).
 - unfold lo2K. apply N2Z.is_nonneg.
 - exact (proj1 (proj2 (upper_guard ka i t K G M E))).
Qed.
Local Opaque lin3e308_narrow.meter lin3e83_law.pK lin3e38_k2.kap2K currentR root_fits.
Lemma five_nonnegative Q : (0<=currentR 5 8 Q)%Z.
Proof.
 apply (current_positive 5 8 0 Q ltac:(lia) ltac:(lia) (five_exp 0)).
 assert (G:gates 5 (indexAt 8 0) (waitingAt 8 0)) by (apply five_gates;lia).
 assert (M:margin 5 (indexAt 8 0) (waitingAt 8 0)).
 { unfold margin,smallIndex. rewrite five_clock. apply Z.leb_le;vm_compute;reflexivity. }
 exact (guard_positive 5 8 0 ltac:(clear;lia) G M (five_exp 0)).
Qed.
Theorem five_root Q : root_fits 5 8 Q <-> Q<=195.
Proof.
 split.
 - intro T. destruct (le_dec 196 Q) as [L|L];[|clear -L;lia].
   exfalso. refine (heavy_root 5 8 Q ltac:(clear;lia) (five_exp Q) (five_nonnegative Q) _ _ T).
   + unfold markerAt. clear -L.
     assert (B:98<=(Q+1)/2) by (apply Nat.div_le_lower_bound;lia). lia.
   + exact (Z.le_trans _ _ _ after_price
       (Z.mul_le_mono_nonneg_l _ _ (2^270)%Z ltac:(clear;lia) (five_rise 196 Q L))).
 - intro L. refine (light_root 5 8 Q ltac:(lia) (five_exp Q) _ _).
   + unfold markerAt.
     assert (B:(Q+1)/2<99) by (apply Nat.div_lt_upper_bound;lia). lia.
   + exact (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ (2^300)%Z
       ltac:(clear;lia) (five_rise Q 195 L)) before_price).
Qed.
Theorem five_root_prefix v h b Q q :
 fits_at (lowD 5 v) (established 8 h b) Q (currentR 5 8 Q) q <->
 q=0 \/ Q+q<=196.
Proof.
 destruct q as [|a].
 - split;[auto|intro;unfold fits_at;intros F;exfalso;clear -F;lia].
 - rewrite root_date by (try apply five_exp;lia). rewrite five_root. lia.
Qed.

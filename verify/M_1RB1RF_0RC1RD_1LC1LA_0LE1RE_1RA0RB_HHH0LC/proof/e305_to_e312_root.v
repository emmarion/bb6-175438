(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e184_to_e227_upper e227_to_e335_child e232_to_e493_land e252_to_e391_range e26_to_e485_digits e290_to_e549_weight
 e304_to_e309_five e305_to_e311_small e305_to_e568_ratio e308_clock_to_five e309_factors_to_numbers e30_to_e40_chk e38_to_e579_speed e39_to_w08_pow
 e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor.
From L3 Require lin3e311_initial.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e305_root.
Import lin3e27_geo lin3e38_k2 lin3e40_w4 lin3e224_class lin3e224_guard lin3e38_fin lin3e228_capacity lin3e227_relay.
Local Open Scope Z_scope.
Local Opaque balanced kap2K lin3e92_inv.remT vL M2K.
Lemma last_weight ka i t j :
 (3<=ka)%nat ->
 (forall a, (a<=j)%nat -> checkAt ka (i+8*a) (t+2*a)) ->
 lam2^Z.of_nat j*vL lam2 (kap2K ka) (balanceAt ka i t)<=vL lam2 (kap2K ka) (M2K ka).
Proof.
 intro K. assert (L:2<=lam2) by exact (lamT_ge 0).
 unfold balanceAt. revert i t. induction j as [|j IH];intros i t H.
 - destruct (H 0%nat ltac:(lia)) as (G & M & E). rewrite !Nat.add_0_r in G,M,E.
   rewrite Z.pow_0_r,Z.mul_1_l. apply vL_mono';[exact L|].
   exact (upper_range _ _ (upper_guard _ _ _ K G M E)).
 - destruct (H 0%nat ltac:(lia)) as (G & M & E). rewrite !Nat.add_0_r in G,M,E.
   assert (T:forall a,(a<=j)%nat -> checkAt ka (i+8+8*a) (S (S t)+2*a)).
   { intros a A. replace (i+8+8*a)%nat with (i+8*S a)%nat by lia.
     replace (S (S t)+2*a)%nat with (t+2*S a)%nat by lia. apply H. lia. }
   specialize (IH _ _ T). rewrite (cycle_shift _ _ _ K G),affine_next in IH.
   rewrite (proj1 (vL_aff lam2 L _ _ _) eq_refl) in IH.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   rewrite (Z.mul_comm lam2 (_^_)),<-Z.mul_assoc. exact IH.
Qed.
Local Transparent vL.
Lemma sufficient_bits j k r M X E :
 0<=r -> 0<=k -> 0<=M -> M<=X -> 0<=E -> E+1<=35*Z.of_nat j ->
 lam2^Z.of_nat j*vL lam2 k r<=vL lam2 k M ->
 2^E*vL lam2 k r<=lam2*X.
Proof.
 intros R K B D F W H.
 assert (L:2^35<=lam2) by (unfold lam2;lia).
 assert (Y:2^(E+1)<=lam2^Z.of_nat j).
 { eapply Z.le_trans;[apply Z.pow_le_mono_r;[lia|exact W]|].
   rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l;lia. }
 assert (V:k<=vL lam2 k r) by (unfold vL;nia).
 assert (U:k<=2^E*vL lam2 k r).
 { assert (1<=2^E) by (apply (Z.pow_le_mono_r 2 0);lia). nia. }
 assert (T:2^(E+1)*vL lam2 k r<=vL lam2 k M).
 { eapply Z.le_trans;[|exact H]. apply Z.mul_le_mono_nonneg_r;lia. }
 rewrite Z.pow_add_r,Z.pow_1_r in T by lia.
 unfold vL at 2 in T. nia.
Qed.
End lin3e305_root.

Module lin3e310_early.
Import lin3e83_law lin3e224_class lin3e259_block lin3e308_window lin3e228_loop lin3e259_index lin3e35_hcr lin3e92_crossz.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma early_base ka : 5<=ka -> (3700+2*Z.of_nat ka<=pK ka)%Z.
Proof.
 intro K. induction K as [|k K IH].
 - rewrite five_clock. lia.
 - rewrite !pK_l in *.
   pose proof (lK_Z k ltac:(lia)) as A. pose proof (lK_Z (S k) ltac:(lia)) as B.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r in B by lia. lia.
Qed.
Theorem early_room ka A Q a :
 5<=ka -> 2<=A -> largeExp ka (indexAt A Q) (waitingAt A Q) ->
 markerAt A (Q+a)<49 ->
 window ka (indexAt A Q) (waitingAt A Q) (a+2).
Proof.
 intros K B E M. rewrite window_clock by exact B. split;[exact E|].
 split;[lia|]. unfold markerAt in M.
 pose proof (Nat.div_mod (Q+a+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (Q+a+1) 2 ltac:(lia)).
 pose proof (early_base _ K). lia.
Qed.
End lin3e310_early.

Module lin3e311_bounds.
Import lin3e27_geo lin3e302_rise lin3e38_lvl lin3e38_k2 lin3e39_inst lin3e305_room lin3e311_initial lin3e309_factors lin3e309_cost lin3e309_five
 lin3e308_clock lin3e308_narrow lin3e259_block.
Local Open Scope Z_scope.
Lemma numerical_weight :
 2^2140*meter 5 8 144<=base_power 5<=2^2141*meter 5 8 144.
Proof. split;apply Z.leb_le;vm_compute;reflexivity. Qed.
Definition weight0 := root_value 5 8 144.
Definition weight1 := upward (PL 5 1) (lamT 0) 78 weight0.
Definition weight2 := upward (PL 5 2) (lamT 1) 18 weight1.
Lemma initial_constant l k r S : 2<=l -> 0<=r -> 2^2066*vL l k r<=S ->
 0<=vL l k r -> k<=S.
Proof.
 intros L R B U. assert (A:vL l k r<=S) by lia. unfold vL in A. clear - A L R;nia.
Qed.
Local Opaque currentR kap2K vL.
Lemma scale_zero ka : lam2*root_power ka=row_scale ka 0.
Proof. reflexivity. Qed.
Lemma start_limits :
 0<=weight0 /\ 2^2066*weight0<=row_scale 5 0 /\
 row_scale 5 0<=2^2072*weight0 /\ kapT 5 0<=row_scale 5 0.
Proof.
 pose proof (ratio_positive 5 8 144 ltac:(lia) (five_exp 144)) as [P [X V]].
 pose proof (initial_amount _ _ _ _ lam2 P X ltac:(clear;unfold lam2;lia)
     (root_ratio 5 8 144 ltac:(clear;lia) (five_exp 144)) numerical_weight) as [U L].
 rewrite scale_zero in U,L.
 split;[exact V|]. split;[exact U|]. split;[exact L|].
 exact (initial_constant lam2 (kap2K 5) (currentR 5 8 144) (row_scale 5 0)
  ltac:(clear;unfold lam2;lia) (five_nonnegative 144) U V).
Qed.
End lin3e311_bounds.

Module lin3e311_rows.
Import lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e305_room lin3e304_prefix lin3e305_transfer lin3e311_kappa lin3e311_failure lin3e311_bounds
 lin3e311_bits.
Local Open Scope Z_scope.
Local Opaque weight0 kapT lamT row_scale lin3e302_rise.upward lin3e305_rate.depth_unit.
Theorem middle_bounds :
 0<=weight1 /\ 2^1781*weight1<=row_scale 5 1 /\
 row_scale 5 1<=2^1810*weight1 /\ kapT 5 1<=row_scale 5 1.
Proof.
 destruct start_limits as (B & W & D & K).
 assert (P:(0<78)%nat) by (clear;lia).
 split;[exact (weight_nonneg (PL 5 1) (lamT 0) 78 weight0 (lamT_ge 0) B)|].
 split.
 - exact (transfer_step 5 0 78 weight0 2066 1781 P B ltac:(clear;lia)
      ltac:(clear;vm_compute;discriminate) W).
 - split;[|exact (next_constant 5 0 ltac:(clear;lia) K)].
   exact (upward_large 5 0 78 weight0 153 105 2072 1810 P B
     ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)
     (proj1 transfer_bits) (proj2 transfer_bits) ltac:(clear;lia) D).
Qed.
Lemma top_bounds : 0<=weight2 /\ 2^1229*weight2<=row_scale 5 2.
Proof.
 destruct middle_bounds as (B & W & _).
 split.
 - exact (weight_nonneg (PL 5 2) (lamT 1) 18 weight1 (lamT_ge 1) B).
 - exact (transfer_step 5 1 18 weight1 1781 1229 ltac:(clear;lia) B ltac:(clear;lia)
      ltac:(clear;vm_compute;discriminate) W).
Qed.
End lin3e311_rows.

Module lin3e312_test.
Import lin3e41_tow lin3e38_lvl lin3e263_age lin3e39_inst lin3e290_peak lin3e302_rise lin3e302_test lin3e27_geo lin3e303_exact lin3e304_many.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition local_price ka i mode Q V q :=
 0<q -> fits_weight (lamT i) (threshold ka i) V
   (countAt mode (Q+(q-1))) (q-1).
Definition pass_weight ka i mode Q V :=
 upward (PL ka (S i)) (lamT i) (countAt mode Q) V.
Fixpoint prices_fit ka i n mode Q V q {struct n} :=
 let B:=local_price ka i mode Q V q in
 match n with
 | 0=>B
 | S k=>B /\ prices_fit ka (S i) k (older mode) (upperTime mode Q)
                   (pass_weight ka i mode Q V) (q/4)
 end.
Local Opaque dlam dP dM dkap lamT kapT PL vL.
Lemma local_equiv ka i mode Q q d r :
 LvD d -> numeric_row ka i d ->
 (fits_at d mode Q r q <->
  local_price ka i mode Q (vL (dlam d) (dkap d) r) q).
Proof.
 intros H (P & L & K & M).
 rewrite weight_criterion by exact H. unfold weight_ok,local_price,threshold.
 rewrite M,P,L,K. reflexivity.
Qed.
End lin3e312_test.

Module lin3e312_root.
Import lin3e41_tow lin3e255_tick lin3e263_age lin3e259_block lin3e257_measured lin3e290_peak lin3e303_exact lin3e309_five lin3e309_factors
 lin3e312_test lin3e311_bounds.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition block_prices ka A b m Q q :=
 prices_fit ka 0 (S m) (established A 1 b) Q (root_value ka A Q) q.
Local Opaque currentR lin3e27_geo.vL lin3e39_inst.lamT lin3e304_many.threshold lin3e39_inst.kapT.
Lemma root_local ka v A b Q q : 3<=ka ->
 (local_price ka 0 (established A 1 b) Q (root_value ka A Q) q <->
  fits_at (lowD ka v) (established A 1 b) Q (currentR ka A Q) q).
Proof.
 intro K. symmetry.
 assert (D:LvD (lowD ka v)) by (apply root_ok;exact K).
 assert (M:numeric_row ka 0 (lowD ka v)) by (repeat split;reflexivity).
 exact (local_equiv ka 0 (established A 1 b) Q q (lowD ka v) (currentR ka A Q) D M).
Qed.
Lemma five_first q :
 local_price 5 0 (established 8 1 1) 144 weight0 q <-> q<=52.
Proof.
 unfold weight0. rewrite (root_local 5 3 8 1 144 q ltac:(lia)),five_root_prefix. lia.
Qed.
Lemma weight_one : pass_weight 5 0 (established 8 1 1) 144 weight0=weight1.
Proof. unfold pass_weight. change (countAt (established 8 1 1) 144) with 78. reflexivity. Qed.
Lemma weight_two : pass_weight 5 1 (established 2 0 1) 36 weight1=weight2.
Proof. unfold pass_weight. change (countAt (established 2 0 1) 36) with 18. reflexivity. Qed.
End lin3e312_root.

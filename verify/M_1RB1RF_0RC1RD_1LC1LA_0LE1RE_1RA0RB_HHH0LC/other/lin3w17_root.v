From L3 Require lin3e257_measured lin3e259_index lin3e27_geo lin3e309_factors lin3e504_hist lin3e555_order lin3e663_drift lin3e671_law lin3e83_law lin3f18_sweep lin3i20_start lin3w14_rootg.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e83_law lin3e257_measured lin3e309_factors lin3e504_hist lin3e555_order lin3e671_law lin3e259_index.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate Z.pow.
From L3 Require Import lin3i20_start.
Local Open Scope Z_scope.
Local Opaque rootDate Z.pow lin3e699_guard.lastTurn.
Theorem seed_gap_ap k i : (7<=k)%nat -> 64<=pK k -> (i+2<=rootDate k/2)%nat ->
 lam2*2^35*base_power k<=lin3e555_order.gainAt lam2 (rootDate k) i*(cL20*4096*Yq k 20 5) -> lin3f18_sweep.seedGap k.
Proof.
 intros K P I H. unfold lin3f18_sweep.seedGap. cbv zeta. intros _.
 assert (Hf:(rootDate k/2<=rootDate k)%nat) by (apply Nat.Div0.div_le_upper_bound;lia).
 pose proof (lin3w14_rootg.over_ap k (rootDate k) i K P ltac:(lia) H) as V.
 destruct (lin3e663_drift.reached_bar (lowD k 3) (due k 0%nat) (rootDate k) i ltac:(lia) V) as [_ W].
 assert (M:(rootDate k/2<=markerAt 2 (rootDate k))%nat).
 { unfold markerAt. cbn [Nat.eqb]. apply Nat.Div0.div_le_mono. lia. }
 lia.
Qed.

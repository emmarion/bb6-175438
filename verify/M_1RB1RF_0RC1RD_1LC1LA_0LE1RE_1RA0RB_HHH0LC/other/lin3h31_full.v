From L3 Require lin3e257_exit lin3e27_geo lin3e34_tr lin3e39_inst lin3e525_tick lin3h16_e511_scale lin3h17_e546_gate lin3h22_values lin3h24_two lin3h30_ladder.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e39_inst lin3e257_exit lin3e34_tr lin3e27_geo lin3h16_e511_scale lin3h17_e546_gate lin3e525_tick lin3h22_values lin3h24_two.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Lemma exit_alg l k r v (n:nat) W : 2<=l -> vL l k r=l^Z.of_nat n*W -> vL l k v=muL l^Z.of_nat n*W -> exitR l k r n=v.
Proof.
 intros L A B. unfold exitR. rewrite A.
 assert (P:l^Z.of_nat n<>0) by (apply Z.pow_nonzero;lia).
 replace (muL l^Z.of_nat n*(l^Z.of_nat n*W)) with (muL l^Z.of_nat n*W*l^Z.of_nat n) by ring.
 rewrite (Z.div_mul _ _ P),<-B. unfold vL. replace ((l-1)*v+k-k) with (v*(l-1)) by ring.
 apply Z.div_mul. lia.
Qed.
Lemma alg_move F a w S0 : F*(a*w*S0)=a*(F*(w*S0)).
Proof. ring. Qed.
Lemma ladder_last ka u rs : forall k, rs<>[] -> lad ka u k rs -> mass ka (coefAt u (k+length rs-1)) (last rs 0).
Proof.
 induction rs as [|a rs IH];intros k N L;[congruence|].
 destruct L as [A L]. destruct rs as [|b rs].
 - cbn [last length]. replace (k+1-1)%nat with k by lia. exact A.
 - change (last (a::b::rs) 0) with (last (b::rs) 0).
   replace (k+length (a::b::rs)-1)%nat with (S k+length (b::rs)-1)%nat by (cbn [length];lia).
   apply IH;[discriminate|exact L].
Qed.
Lemma paid_mass ka u P x rs : (length rs<=S u)%nat -> mass ka (wt (S u)) x -> lad ka u 0 rs ->
 mass ka (coefAt (S u) (length rs)) (lastPaid P x rs).
Proof.
 intros H A L. pose proof (@ladder_new true ka u P x rs H A L) as L1.
 pose proof (newL_length P x rs) as N. unfold lastPaid.
 replace (length rs) with (0+length (newL P x rs)-1)%nat by lia.
 apply ladder_last;[|exact L1]. intros E. rewrite E in N. discriminate.
Qed.
Lemma coef_order u1 k1 u2 k2 : (k1<=k2)%nat -> (u1-k1<=u2-k2)%nat -> coefAt u1 k1<=coefAt u2 k2.
Proof.
 intros H1 H2. unfold coefAt. pose proof lam3_four as L4.
 assert (M0:0<muL lam3).
 { unfold muL. lia. }
 assert (HA:muL lam3^Z.of_nat k1<=muL lam3^Z.of_nat k2).
 { apply Z.pow_le_mono_r. exact M0. lia. }
 pose proof (mu_pos k1) as M1. pose proof (wt_mono _ _ H2) as W. pose proof (wt_pos (u1-k1)) as W1.
 revert HA M1 W W1. generalize (muL lam3^Z.of_nat k1),(muL lam3^Z.of_nat k2),(wt (u1-k1)),(wt (u2-k2)). intros. nia.
Qed.
Lemma mass_le ka c1 c2 b d : (7<=ka)%nat -> (ka+7<=@lin3h16_e511_scale.spanT true 2)%nat -> @rootLimit true ka 40 ->
 mass ka c1 b -> mass ka c2 d -> c1<=c2 -> b<=d.
Proof.
 intros K S2 H A B O. pose proof (@mass_sign true ka K S2 H) as Ms. pose proof lam3_four as L4.
 unfold massAt in A,B. unfold vL in A at 1. unfold vL in B at 1.
 match type of Ms with 0<= ?f0 * ?m0 => revert A B Ms L4;generalize lam3;generalize (kap3K ka);generalize m0;generalize f0 end.
 intros f m k l A B Ms L.
 assert (X:0<=(c2-c1)*(f*m)) by (apply Z.mul_nonneg_nonneg;[lia|exact Ms]).
 apply (Z.mul_le_mono_pos_l _ _ (l-1));[lia|].
 replace ((l-1)*d) with ((l-1)*d+k-k) by ring. rewrite B.
 replace ((l-1)*b) with ((l-1)*b+k-k) by ring. rewrite A.
 apply Z.le_0_sub. match goal with |- 0 <= ?e0 => replace e0 with ((c2-c1)*(f*m)) by ring end. exact X.
Qed.
Local Opaque lin3e38_k2.kap2K exitR lam3 kap3K lin3e237_amount.budget3 lin3e504_age.aged lin3e288_reserve.hold ownOf keep lin3e288_reserve.save lin3e271_full.train_cost lin3e229_hit.hitValue.

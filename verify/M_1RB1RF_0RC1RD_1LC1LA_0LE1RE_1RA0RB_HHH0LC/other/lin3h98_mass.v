From L3 Require lin3e127_toti lin3e92_inv lin3h70_root lin3h78_sharp.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e9_unit lin3e27_geo lin3e35_kap lin3e38_sz lin3e38_k2 lin3e38_fin lin3e83_law lin3e223_place lin3e257_measured lin3e259_index lin3e309_factors lin3e547_product lin3e555_order lin3e573_order lin3e697_mass lin3h15_base lin3h15_e504_hist lin3h68_root.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation dueL b k Q := (@lin3h15_e504_hist.due b k Q).
Local Notation rootVal b k u j := (lin3e573_order.valueAt (lowD k 3) (dueL b k 0%nat) u j).
Local Opaque lin3e573_order.valueAt lin3h15_e504_hist.due.
Lemma root_mass (b:Line) k u j : (7<=k)%nat -> (j<=u)%nat ->
 vL lam2 (kap2K k) (rootVal b k u j)=gainAt lam2 u j*startMassL b k.
Proof.
 intros K J. destruct (lin3h70_root.bottom_readyL b k K) as [V _].
 pose proof (lin3e573_order.mass_mark (lowD k 3) (dueL b k 0%nat) u j (proj1 V) J) as H.
 unfold lin3e573_order.capital in H. unfold startMassL. exact H.
Qed.
Lemma vl_le kap x y : vL lam2 kap x<=vL lam2 kap y -> x<=y.
Proof. unfold vL,lam2. lia. Qed.
Theorem limit_under (b:Line) k Q j : (7<=k)%nat -> limitL b k Q -> (j<=markerAt 2 Q)%nat ->
 rootVal b k Q j<=AP (upperP k).
Proof.
 intros K L J.
 assert (M:(markerAt 2 Q<=Q)%nat) by (unfold markerAt;pose proof (Nat.Div0.mul_div_le (Q+1) 2);lia).
 apply (proj1 (full_limitL b k Q)) in L.
 pose proof (root_mass b k Q j K ltac:(lia)) as E.
 pose proof (gain_order lam2 Q j Q (markerAt 2 Q) ltac:(unfold lam2;lia) ltac:(lia) M (le_n _) J) as G.
 change (gainAt lam2 Q (markerAt 2 Q)) with (increase Q) in G.
 pose proof (start_positive b k ltac:(lia)) as SP.
 assert (T:gainAt lam2 Q j*startMassL b k<=increase Q*startMassL b k) by (apply Z.mul_le_mono_nonneg_r;lia).
 rewrite <-E in T. rewrite final_eq in L.
 pose proof (vl_le _ _ _ (Z.le_trans _ _ _ T L)) as X.
 destruct (lin3h70_root.bottom_readyL b k K) as [_ (_ & _ & _ & D & _)].
 change (M2K k<=AP (upperP k)) in D. lia.
Qed.
Definition unit0 ka :=
 let a:=4^Z.of_nat (PK ka) in let w:=base_power ka in (a*a*a)*(w*w*w).
Definition seedLo ka := lin3h78_sharp.mLo*((17*Yq ka 20 5)*9600).
Definition seedHi ka := lin3h78_sharp.mHi*((17*Yq ka 20 5)*9601).
Lemma unit0_nonneg ka : 0<=unit0 ka.
Proof. unfold unit0,base_power. cbv zeta. repeat apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia. Qed.
Theorem start_bracket ka : (6<=ka)%nat -> 2^9<=base_power ka ->
 seedLo ka*unit0 ka<=startMass ka<=seedHi ka*unit0 ka.
Proof.
 intros K W. assert (K3:(3<=ka)%nat) by lia.
 pose proof (lin3h78_sharp.bq_bracket ka W) as HBq. pose proof (lin3h78_sharp.magnify_bracket ka K3) as Mg.
 cbv zeta in HBq,Mg.
 assert (F:lin3e92_inv.expOK 20 5) by (unfold lin3e92_inv.expOK;lia).
 assert (Y:0<=17*Yq ka 20 5) by (assert (0<Yq ka 20 5) by (apply lin3e92_inv.Yq_pos;auto;lia);lia).
 assert (M0:0<=lin3h78_sharp.mLo) by (vm_compute;discriminate).
 unfold seedLo,seedHi,unit0. cbv zeta. rewrite (lin3h78_sharp.start_form ka K).
 set (a:=4^Z.of_nat (PK ka)) in *. set (w:=base_power ka) in *.
 assert (Xa:0<=a*a*a) by (unfold a;repeat apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
 assert (Xw:0<=w*w*w) by (unfold w,base_power;repeat apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
 assert (N96:0<=9600) by lia.
 exact (lin3h78_sharp.scale_bracket _ _ _ (17*Yq ka 20 5) _ _ _ _ _ M0 Xa Y N96 Xw Mg HBq).
Qed.
Lemma chain1 x2 a w : x2=65536*a^4 -> a=16*w^4 -> x2=1048576*((a*a*a)*(w*w*w)*w).
Proof.
 intros E2 Ea.
 assert (A3:x2=65536*(a*a*a)*a) by (rewrite E2;ring).
 assert (A4:a=16*(w*w*w)*w) by (rewrite Ea;ring).
 clear E2 Ea. revert A3 A4. generalize (a*a*a) (w*w*w). intros ca cw A3 A4.
 rewrite A3,A4. ring.
Qed.
Lemma root_unit ka : root_power ka=1048576*(unit0 ka*base_power ka).
Proof.
 unfold unit0,root_power. cbv zeta. apply chain1.
 - exact (lin3h78_sharp.pow_next (PK ka)).
 - exact (base_four ka).
Qed.
Local Opaque Z.pow Yq.
Lemma ap_low P : lin3e38_sz.RegSz P -> 7*4^Z.of_nat P-11<=AP P.
Proof.
 intro A. pose proof (lin3e38_sz.L_A P A). pose proof (lin3e38_sz.n_A P A).
 rewrite (lin3e127_toti.AP_R P A). lia.
Qed.
Lemma below_arith G sL s U w khi C6 :
 0<=G -> 0<=U -> s=16336*sL -> s<=khi*U -> G*khi<=C6*16336*w -> G*sL<=C6*(U*w).
Proof.
 intros PG PU ES S1 B. subst s.
 assert (A1:G*(16336*sL)<=G*(khi*U)) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (A2:G*khi*U<=C6*16336*w*U) by (apply Z.mul_le_mono_nonneg_r;assumption).
 lia.
Qed.

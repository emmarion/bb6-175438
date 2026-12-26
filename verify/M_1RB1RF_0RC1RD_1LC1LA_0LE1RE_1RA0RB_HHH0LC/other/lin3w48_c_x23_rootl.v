From L3 Require lin3e223_place lin3e227_upper lin3e27_geo lin3e309_factors lin3e38_k2 lin3e547_product lin3e697_power lin3e83_law lin3h68_nine lin3h68_root lin3i04_start lin3i20_start lin3w08_root lin3w24_rootg.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e83_law lin3e223_place lin3e227_upper lin3e309_factors lin3e547_product lin3e697_power lin3h68_root.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow.
Local Opaque startMass limitMass.
Lemma sharp_arith v x I mL y lam :
 0<x -> 0<=I -> 0<lam -> 3*v<32*lam*(2^32*x^16) -> y*x^16<=16336*mL*x -> lam*2^37*16336*x<=3*(I*y) -> v<=I*mL.
Proof.
 intros X I0 L U S T.
 assert (X16:0<x^16) by (apply Z.pow_pos_nonneg;lia).
 assert (A:lam*2^37*16336*x*x^16<=3*(I*y)*x^16) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (B:3*I*(y*x^16)<=3*I*(16336*mL*x)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (C:3*v*(16336*x)<32*lam*(2^32*x^16)*(16336*x)) by (apply Z.mul_lt_mono_pos_r;lia).
 assert (E1:32*lam*(2^32*x^16)*(16336*x)=lam*2^37*16336*x*x^16) by ring.
 assert (E2:3*(I*y)*x^16=3*I*(y*x^16)) by ring.
 assert (D:(3*16336*x)*v<(3*16336*x)*(I*mL)).
 { assert (E3:3*I*(16336*mL*x)=(3*16336*x)*(I*mL)) by ring. assert (E4:3*v*(16336*x)=(3*16336*x)*v) by ring. lia. }
 apply Z.mul_lt_mono_pos_l in D;lia.
Qed.
Theorem line_toll_sharp k a :
 (7<=k)%nat -> 64<=pK k ->
 lam2*2^37*16336*base_power k<=3*(lin3e697_power.paired^Z.of_nat (S a)*(lin3i20_start.cL20*4096*Yq k 20 5)) ->
 rootFullL true k (S (S (2*a))) /\ ~limitL true k (S (S (2*a))) /\ rootFirstL true k (S (S (2*a))).
Proof.
 intros K P T. assert (K6:(6<=k)%nat) by lia.
 assert (Pp:0<=lin3e697_power.paired) by (vm_compute;discriminate).
 destruct (lin3e697_power.paid_pair (S a)) as [B _]. rewrite (lin3w08_root.twice_next a) in B.
 assert (Tl:vL lam2 (kap2K k) (tollL (upperP k))<=increase (S (S (2*a)))*startMassL true k).
 { pose proof (lin3w24_rootg.toll_mass k K) as U.
   destruct (lin3i20_start.sharp_start k K6 P) as [Sh Er]. rewrite Er in U.
   rewrite (mass_scale true k K6) in Sh. unfold seedFactor in Sh.
   rewrite B.
   assert (Bp:0<base_power k) by (unfold base_power;apply Z.pow_pos_nonneg;lia).
   assert (I0:0<=lin3e697_power.paired^Z.of_nat (S a)) by (apply Z.pow_nonneg;exact Pp).
   exact (sharp_arith _ _ _ _ _ lam2 Bp I0 ltac:(vm_compute;reflexivity) U Sh T). }
 destruct (full_afterL true k _ K Tl) as [F N]. split;[exact F|]. split;[exact N|].
 exact (lin3h68_nine.full_first true k _ (lin3h68_nine.even_form a) F).
Qed.
Theorem line_root_sharp k a :
 (7<=k)%nat -> 64<=pK k -> 0<Yq k 17 4 ->
 increase (S (2*a))*Yq k 17 4*lin3i04_start.N1<=lin3i04_start.N2*base_power k ->
 lam2*2^37*16336*base_power k<=3*(lin3e697_power.paired^Z.of_nat (S a)*(lin3i20_start.cL20*4096*Yq k 20 5)) ->
 firstOverL true k (S (S (2*a))) /\ rootFirstL true k (S (S (2*a))) /\ rootDateL true k=S (S (2*a)).
Proof.
 intros K P64 Y L T. pose proof (lin3w08_root.line_sharp k _ K P64 Y L) as Lim.
 destruct (line_toll_sharp k a K P64 T) as (_ & N & G).
 pose proof (root_pinL true k _ K Lim N) as D.
 pose proof (root_dateL true k K) as O. rewrite D in O. exact (conj O (conj G D)).
Qed.

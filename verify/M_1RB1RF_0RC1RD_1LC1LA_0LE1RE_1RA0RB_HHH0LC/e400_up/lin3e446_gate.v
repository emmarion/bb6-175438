From L3 Require lin3e223_place lin3e227_upper lin3e257_measured lin3e27_geo lin3e305_room lin3e318_ratio lin3e322_limits lin3e322_scale lin3e324_norm lin3e324_price lin3e374_dates lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e438_guard lin3e445_end lin3e445_loop lin3e446_rise lin3e9_unit.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e38_sz lin3e38_k2 lin3e38_lvl lin3e223_place lin3e305_room lin3e227_upper lin3e9_unit lin3e318_ratio lin3e322_limits lin3e322_scale lin3e438_guard lin3e324_norm lin3e324_price lin3e374_dates lin3e446_rise lin3e445_loop lin3e445_end lin3e257_measured.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma direct_toll l k x t : 10000<=l -> 0<=x -> k<=l*x -> t<=11*x ->
 1000*vL l k t<=12000*l*x.
Proof. unfold vL. intros. nia. Qed.
Lemma root_toll P l k : RegSz P -> 10000<=l -> k<=l*4^Z.of_nat P ->
 1000*vL l k (tollL P)<=12000*l*4^Z.of_nat P.
Proof.
 intros R L H. apply direct_toll;[exact L|apply Z.pow_nonneg;lia|exact H|].
 pose proof (proj1 R). pose proof (L_A P R). pose proof (p4_large P ltac:(lia)).
 unfold tollL. rewrite (UK_R P R). lia.
Qed.
Local Opaque vL lin3e257_gate.outR muL kap2K upperP AP tollL lin3e227_relay.balanceAt.
Lemma cap_root ka v r j :
 (3<=ka)%nat ->
 costR j*vL lam2 (kap2K ka) r<=capR j 6900*sizeR ka ->
 last_cap (lowD ka v) r j.
Proof.
 intros K U. pose proof (wide_price (upperP ka) lam2 (kap2K ka) (regPL ka 1 K)
    ltac:(change (10000<=lam2);unfold lam2;lia) (kap_all ka 0 K)) as B.
 exact (cap_up lam2 (kap2K ka) r (AP (upperP ka)) (Z.of_nat j) 6900 (sizeR ka)
    ltac:(unfold lam2;lia) B U).
Qed.
Theorem root_guard ka irr v A Q j :
 (3<=ka)%nat -> kap2K ka<=lam2*sizeR ka ->
 let V:=level_weight ka irr A Q in
 costR j*V<=capR j 6900*sizeR ka -> capR (S j) 12000*sizeR ka<=costR (S j)*V ->
 root_price ka irr v A Q (S j).
Proof.
 intros K M V U D.
 assert (L:10000<=lam2) by (unfold lam2;lia).
 assert (B:2<=lam2) by lia.
 pose proof (root_toll _ _ _ (regPL ka 1 K) L M) as T.
 split.
 - right. exact (cap_root ka v (remB ka irr A Q) j K U).
 - exact (over_bound (lowD ka v) (remB ka irr A Q) (S j) _ B
    (cap_down lam2 (kap2K ka) (remB ka irr A Q) (tollL (upperP ka))
      (Z.of_nat (S j)) 12000 (sizeR ka) B T D)).
Qed.

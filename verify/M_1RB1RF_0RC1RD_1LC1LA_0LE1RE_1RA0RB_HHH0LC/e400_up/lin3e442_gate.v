From L3 Require lin3e227_upper lin3e27_geo lin3e305_room lin3e316_place lin3e318_ratio lin3e321_band lin3e321_compare lin3e322_limits lin3e322_scale lin3e38_lvl lin3e38_sz lin3e39_inst lin3e40_w4 lin3e41_fin lin3e438_guard lin3e442_slide.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e39_inst lin3e321_band lin3e321_compare lin3e305_room lin3e40_w4 lin3e227_upper lin3e318_ratio lin3e322_limits lin3e316_place lin3e322_scale lin3e41_fin lin3e438_guard lin3e442_slide.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma toll_price l k x t :
 10000<=l -> 0<=x -> 2*k<=l*x -> t<=11*x ->
 1000*vL l k t<=12000*l*x.
Proof. unfold vL. intros. nia. Qed.
Lemma toll_room P l k :
 RegSz P -> 10000<=l -> 2*k<=l*4^Z.of_nat P ->
 1000*vL l k (tollL P)<=12000*l*4^Z.of_nat P.
Proof.
 intros R L H. apply toll_price;[exact L|apply Z.pow_nonneg;lia|exact H|].
 pose proof (proj1 R). pose proof (L_A P R). pose proof (p4_large P ltac:(lia)).
 unfold tollL. rewrite (UK_R P R). lia.
Qed.
Definition price_shift l k := l*l^k<=muL l^k /\ 4*muL l^k<=5*(l*l^k).
Lemma shift_bounds i k V x :
 0<=x -> price_shift (lamT 1) (Z.of_nat k) ->
 num (i+k)*V<=deno (i+k) 6900*x ->
 deno (S i+k) 15000*x<=num (S i+k)*V ->
 num i*(lamT 1*V)<=deno i 6900*x /\ deno (S i) 12000*x<=num (S i)*(lamT 1*V).
Proof.
 intros X [U D] A B.
 assert (L:0<lamT 1) by (pose proof (lamT_ge 1);lia).
 assert (M:0<muL (lamT 1)) by (unfold muL;lia).
 unfold num,deno in A,B. rewrite !Nat2Z.inj_add in A,B.
 split.
 - exact (move_upper _ _ _ (Z.of_nat i) V x L M (Nat2Z.is_nonneg _) (Nat2Z.is_nonneg _) X U A).
 - exact (move_lower _ _ _ (Z.of_nat (S i)) V x L M (Nat2Z.is_nonneg _) (Nat2Z.is_nonneg _) X D B).
Qed.
Local Opaque lamT kapT muL vL unit_size lin3e9_unit.AP tollL num deno.
Theorem place_at_lower_toll ka a b c r V j :
 let d:=d3K ka a b c in
 (3<=ka)%nat -> 2*kapT ka 1<=lamT 1*unit_size ka ->
 V=vL (lamT 1) (kapT ka 1) r ->
 num j*V<=deno j 6900*unit_size ka ->
 deno (S j) 12000*unit_size ka<=num (S j)*V ->
 place_guard d r (S j).
Proof.
 intros d K Half -> C T.
 assert (Large:10000<=lamT 1) by (vm_compute;discriminate).
 pose proof (lamT_ge 1) as L.
 pose proof (toll_room _ _ _ (regPL ka 2 K) Large Half) as Y.
 pose proof (wide_price _ _ _ (regPL ka 2 K) Large (kap_all ka 1 K)) as X.
 split.
 - right. exact (cap_up (lamT 1) (kapT ka 1) r _ (Z.of_nat j) 6900 (unit_size ka) L X C).
 - exact (over_bound d r (S j) _ L (cap_down (lamT 1) (kapT ka 1) r _ (Z.of_nat (S j)) 12000 (unit_size ka) L Y T)).
Qed.

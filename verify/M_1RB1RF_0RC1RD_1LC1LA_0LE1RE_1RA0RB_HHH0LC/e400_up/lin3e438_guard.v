From L3 Require lin3e27_geo lin3e305_room lin3e316_place lin3e318_ratio lin3e321_band lin3e321_compare lin3e322_limits lin3e322_scale lin3e38_lvl lin3e38_sz lin3e39_inst lin3e40_w4 lin3e41_fin lin3e9_unit.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e39_inst lin3e321_band lin3e321_compare lin3e305_room lin3e40_w4 lin3e9_unit lin3e318_ratio lin3e322_limits lin3e316_place lin3e322_scale lin3e41_fin.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cap_price l k x a : 10000<=l -> 0<=k -> 0<=x -> 7*x<=a ->
 6900*l*x<=1000*vL l k a.
Proof. unfold vL. intros. nia. Qed.
Lemma wide_price P l k :
 RegSz P -> 10000<=l -> 0<=k ->
 6900*l*4^Z.of_nat P<=1000*vL l k (AP P).
Proof.
 intros R L K. apply cap_price;[exact L|exact K|apply Z.pow_nonneg;lia|].
 pose proof (proj1 R) as G. rewrite (AP_R P R). pose proof (L_A P R).
 pose proof (p4_large P ltac:(pose proof (proj1 R);lia)).
 lia.
Qed.
Local Opaque lamT kapT muL vL unit_size AP lin3e227_upper.tollL num deno.
Theorem place_after ka a b c r V j :
 let d:=d3K ka a b c in
 (3<=ka)%nat -> 2*kapT ka 1<=lamT 1*unit_size ka ->
 V=vL (lamT 1) (kapT ka 1) r ->
 num j*V<=deno j 6900*unit_size ka ->
 deno (S j) 15000*unit_size ka<=num (S j)*V ->
 place_guard d r (S j).
Proof.
 intros d K Half -> C T.
 assert (Large:10000<=lamT 1) by (vm_compute;discriminate).
 pose proof (lamT_ge 1) as L.
 destruct (gates_regular (PL ka 2) (lamT 1) (kapT ka 1) (regPL ka 2 K) Large
    (kap_all ka 1 K) Half) as (_ & _ & _ & Y).
 pose proof (wide_price _ _ _ (regPL ka 2 K) Large (kap_all ka 1 K)) as X.
 split.
 - right. exact (cap_up (lamT 1) (kapT ka 1) r _ (Z.of_nat j) 6900 (unit_size ka) L X C).
 - exact (over_bound d r (S j) _ L (cap_down (lamT 1) (kapT ka 1) r _ (Z.of_nat (S j)) 15000 (unit_size ka) L Y T)).
Qed.
Local Opaque place_guard.

From L3 Require lin3e227_upper lin3e257_gate lin3e27_geo lin3e305_room lin3e318_ratio lin3e321_band lin3e321_compare lin3e322_limits lin3e322_scale lin3e38_lvl lin3e38_sz lin3e39_inst lin3e41_fin lin3e41_tow.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e321_band lin3e321_compare lin3e322_limits lin3e305_room lin3e318_ratio lin3e322_scale lin3e227_upper lin3e257_gate.
From Coq Require Import List.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e38_sz.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma price_limits l k x t :
 10000<=l -> 1000<=x -> 0<=k -> k<=l*x -> 10*x<=t -> 3*t<=32*x ->
 1000*vL l k (t+8*x)<=20000*l*x /\
 24900*l*x<=1000*vL l k (25*x) /\ 25*x<t+16*x.
Proof. intros. unfold vL. repeat split;nia. Qed.
Lemma price_inside P l k : RegSz P -> 10000<=l -> 0<=k ->
 let x:=4^Z.of_nat P in let t:=tollL P in
 k<=l*x ->
 1000*vL l k (t+8*x)<=20000*l*x /\
 24900*l*x<=1000*vL l k (25*x) /\ 25*x<t+16*x.
Proof.
 intros R L K x t H. apply price_limits; try assumption.
 all: pose proof (proj1 R); pose proof (p4_large P ltac:(lia)); pose proof (L_A P R);
   unfold x,t,tollL;rewrite ?(UK_R P R);lia.
Qed.
From L3 Require Import lin3e41_fin.
Local Open Scope Z_scope.
Definition pay_band d r j :=
 let x:=4^Z.of_nat (dP d) in
 8*x<=outR d r j-tollL (dP d)<16*x.
Local Opaque lamT kapT muL vL unit_size lin3e9_unit.AP tollL num deno.
Theorem paid_at ka a b c r V j :
 let d:=d3K ka a b c in
 (3<=ka)%nat -> 2*kapT ka 1<=lamT 1*unit_size ka ->
 V=vL (lamT 1) (kapT ka 1) r ->
 deno j 20000*unit_size ka<=num j*V<=deno j 24900*unit_size ka ->
 pay_band d r j.
Proof.
 intros d K Half -> [T C].
 assert (Large:10000<=lamT 1) by (vm_compute;discriminate).
 assert (L:2<=lamT 1) by lia.
 pose proof (kap_all ka 1 K) as M.
 assert (H:kapT ka 1<=lamT 1*unit_size ka) by lia.
 destruct (price_inside _ _ _ (regPL ka 2 K) Large M H) as (Y & X & Z0).
 pose proof (over_bound d r j _ L
   (cap_down (lamT 1) (kapT ka 1) r _ (Z.of_nat j) 20000 (unit_size ka) L Y T)) as Lo.
 pose proof (under d r j _ L
   (cap_up (lamT 1) (kapT ka 1) r _ (Z.of_nat j) 24900 (unit_size ka) L X C)) as Hi.
 change (8*4^Z.of_nat (PL ka 2)<=outR d r j-tollL (PL ka 2)<16*4^Z.of_nat (PL ka 2)). lia.
Qed.

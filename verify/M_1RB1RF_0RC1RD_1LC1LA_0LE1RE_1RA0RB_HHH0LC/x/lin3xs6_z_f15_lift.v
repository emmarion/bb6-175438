(* lin3xs6_z_f15_lift: lin3f15_lift WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f15_lift. *)
From L3 Require lin3b1_jump lin3e105_skel lin3e111_marg lin3e131_foldw lin3e136_foldv lin3e51_wakef lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e731_render lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e51_wakef lin3e105_skel lin3e111_marg lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e131_foldw lin3e136_foldv lin3e731_render lin3e93_sweep.
From L3 Require Import lin3e136_foldv lin3e93_sweep.
From L3 Require Import lin3e136_foldv lin3e93_sweep.
From L3 Require Import lin3e111_marg lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3f15_lift.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Local Open Scope nat_scope.
Local Opaque vfrzW frz1F.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque p4 vtrain BQ.
Local Transparent vtrain.
Local Open Scope nat_scope.
Theorem frozen_lift r P Y Pw (b:bool) q s g :
 let p:=2*Pw+3 in let q1:=if b then q else q-1 in
 rOK r -> rOK (r+1) -> 128<=P -> p<=P -> 66<=q -> q+p<=limit P ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*p4 P)%Z -> bchk p g=true ->
 (64<=Y)%Z -> (lin3xs6_rel.liftR r (Y) (q1+p)) ->
 (BQ (q1+p)<=Z.of_N (g-bneed p)<=64*Y)%Z ->
 (if b then margin r (p4 P) KE 0 q 3 s else margin r (p4 P) KV 0 q 3 s) ->
 exists a,vitemV s (Bword Pw g)=Some a /\
  margin (r+1) Y K1 1 (q1+p+2) (rN (g-bneed p)) a.
Proof.
 intros p q1 R0 R1 L J Q U Rm Sc G Y0 Lf Gp H.
 pose proof (big_price _ L) as X.
 assert (P1:1<=p<=P) by (unfold p in *;lia).
 assert (X0:(0<=p4 P)%Z) by lia.
 assert (Rp:(1<=r)%Z) by (unfold rOK in R0;lia).
 destruct b.
 - destruct (frozen_e r _ 0 q p s g R0 X ltac:(lia) Rm Sc G H) as (a & Eq & Pw' & Bw & Next).
   cbn [Nat.eqb flipH] in Next.
   destruct (units_from r P 1 q 0 a p R0 L P1 ltac:(lia) U ltac:(left;reflexivity) Next) as (d & V & Last).
   pose proof (lift_reserve r _ Y _ _ _ _ _ Rp X0 ltac:(lia) Lf Last) as Last2.
   destruct (end_false (r+1)%Z _ 1 (q+p) d (g-bneed p)%N R1 Y0 ltac:(lia) Gp Last2) as (y & O & End).
   exists y. split;[|exact End].
   cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
 - destruct (frozen_v r _ 0 q p s g R0 X ltac:(lia) Rm Sc G H) as (a & Eq & Pw' & Bw & Next).
   cbn [Nat.eqb flipH] in Next. fold q1 in Next.
   destruct (units_from r P 1 q1 4 a p R0 L P1 ltac:(unfold q1;lia) ltac:(unfold q1;lia) ltac:(right;reflexivity) Next) as (d & V & Last).
   pose proof (lift_reserve r _ Y _ _ _ _ _ Rp X0 ltac:(lia) Lf Last) as Last2.
   destruct (end_false (r+1)%Z _ 1 (q1+p) d (g-bneed p)%N R1 Y0 ltac:(unfold q1;lia) Gp Last2) as (y & O & End).
   exists y. split;[|exact End].
   cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
Qed.

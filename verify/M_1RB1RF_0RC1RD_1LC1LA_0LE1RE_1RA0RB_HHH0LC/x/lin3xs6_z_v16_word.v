(* lin3xs6_z_v16_word: lin3v16_word WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v16_word. *)
From L3 Require lin3b1_jump lin3e105_skel lin3e111_marg lin3e131_foldw lin3e136_foldv lin3e51_wakef lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e731_render lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e51_wakef lin3e105_skel lin3e111_marg lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e131_foldw lin3e136_foldv lin3e731_render lin3e93_sweep.
From L3 Require Import lin3e136_foldv lin3e93_sweep.
From L3 Require Import lin3e136_foldv lin3e93_sweep.
From L3 Require Import lin3e111_marg lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3e93_sweep.
From L3 Require Import lin3v16_word.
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
Theorem frozen_dead r P Pw (b:bool) q s g :
 let p:=2*Pw+3 in
 rOK r -> 128<=P -> p<=P -> 66<=q -> q+p+1<=limit P ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*p4 P)%Z -> bchk p g=true ->
 (BQ (q+p)<=Z.of_N (g-bneed p))%Z -> (BQ (q+p+1)<=Z.of_N (g-bneed p)<=64*p4 P)%Z ->
 (if b then margin r (p4 P) KE 1 q 3 s else margin r (p4 P) KV 1 q 3 s) ->
 exists a,vitemV s (Bword Pw g)=Some a /\
  margin r (p4 P) K1 0 (q+p+(if b then 3 else 2)) (rN (g-bneed p)) a.
Proof.
 intros p R0 L J Q U Rm Sc G Gq Gp H.
 pose proof (big_price _ L) as X.
 assert (P1:1<=p<=P) by (unfold p in *;lia).
 destruct b.
 - destruct (frozen_e r _ 1 q p s g R0 X ltac:(lia) Rm Sc G H) as (a & Eq & Pw' & Bw & Next).
   cbn [Nat.eqb flipH] in Next.
   destruct (units_from r P 0 (S q) 0 a p R0 L P1 ltac:(lia) ltac:(lia) ltac:(left;reflexivity) Next) as (d & V & Last).
   destruct (end_false r _ 0 (S q+p) d (g-bneed p)%N R0 X ltac:(lia)
     ltac:(replace (S q+p) with (q+p+1) by lia;exact Gp) Last) as (y & O & End).
   exists y. split;[|replace (q+p+3) with (S q+p+2) by lia;exact End].
   cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
 - destruct (frozen_v r _ 1 q p s g R0 X ltac:(lia) Rm Sc G H) as (a & Eq & Pw' & Bw & Next).
   cbn [Nat.eqb flipH] in Next.
   destruct (units_from r P 0 q 4 a p R0 L P1 ltac:(lia) ltac:(lia) ltac:(right;reflexivity) Next) as (d & V & Last).
   destruct (end_false r _ 0 (q+p) d (g-bneed p)%N R0 X ltac:(lia)
     ltac:(split;[exact Gq|exact (proj2 Gp)]) Last) as (y & O & End).
   exists y. split;[|exact End].
   cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
Qed.

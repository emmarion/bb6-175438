From BusyCoq Require TM.
From L3 Require lin3d31_orbit.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e212_short lin3e36_resK lin3e115_entry lin3e20_asc lin3e9_unit lin3e9_inv lin3e222_child lin3e221_blocks lin3e221_place lin3e223_place lin3e223_token lin3b2_rle lin3e30_carry lin3e20_zone lin3e227_walk lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem from_ascent ka nn b t l s m g d z X z' Rt :
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 token_floor ka (i4K ka b) t -> enables ka (i6K ka b) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 (s<=2*LpN (above ka))%N ->
 (Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) s)=d)%Z ->
 AscV (upperP ka) (Z.of_N (bigToken s m)) d z X z' ->
 let i:=i6K ka b in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 exists c', ascent ka (two_more ka b l) (blocks ka (i4K ka b) t) s m g
     (denZ (upperP ka) z Rt) -[tm]->+ c' /\
 pairState ka (b+2) (S t) (Placed w) l (denZ (upperP ka) z' Rt) c'.
Proof.
 intros K F J A E U T D H i w. rewrite upperSize in T,D.
 set (G:=N.of_nat (afterChild ka g)).
 destruct (H s m G T eq_refl ltac:(unfold G;lia) Rt [])
    as (Gs & R1 & Bs & s1 & m1 & Ge & BN & a & Rr & Z0 & (B & _ & P) & Q & R).
 rewrite !app_nil_r in Q.
 set (L:=ls (two_more ka b l) (btoks (blocks ka (i4K ka b) t))).
 destruct (end_run L _ _ _ _ _ _ _ _ _ Q B) as (C & V & Y).
 destruct (hidden_walk ka nn b t X l _ _ _ _ K F J A E U V Y R) as (O & dst & Run & W).
 split;[exact O|]. exists dst. split;[|exact W].
 specialize (P L (den R1 0inf)).
 unfold G in P. rewrite Nat2N.id,lin3d31_orbit.phiO_N in P.
 unfold ascent,denZ. rewrite Z0,trailRuns_den,upperSize.
 exact (evstep_progress_trans _ _ _ _ P (progress_trans _ _ _ _ C Run)).
Qed.

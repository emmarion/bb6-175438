From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d31_orbit lin3d40_hp lin3w_wipe.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3w_episodes.
Import ListNotations.
From L3 Require Import lin3s3_ret lin3e9_unit lin3e9_inv lin3e494_front lin3e486_front lin3e494_place lin3e222_child lin3e223_place lin3e223_token lin3e506_follow lin3e20_zone lin3e20_asc lin3b2_rle lin3e9_ret lin3e30_carry lin3e13_turn lin3e506_wipe lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma walk_stripe ka b t X l r Bs a Rr :
 6<=ka -> 2*(2+t)+5<=b+2<=12*ka -> lowerTrail ka (b+2) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 ge2 Bs -> (2<=a)%N ->
 gapsR Bs ([S0]^^(N.to_nat (a-2)) *> den Rr 0inf) = [S0]^^(N.to_nat (X-2)) *> r ->
 let i:=b+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 Walk (ls (two_in ka b l) (btoks (stripe ka b t))) Bs a Rr
   -[tm]->+ placed ka i (S t) l w r.
Proof.
 intros K F J U B V R i w.
 set (k:=N.to_nat (a-2)).
 set (W:=repeat Tp (S k)).
 assert (D:rs (tl0 (lin3w_episodes.fw (btoks Bs) W)) (den Rr 0inf) =
   [S0]^^(N.to_nat (X-2)) *> r).
 { rewrite walk_blocks by (exact B || reflexivity).
   change (gapsR Bs (rs (repeat Tp k) (den Rr 0inf))=[S0]^^(N.to_nat (X-2)) *> r).
   rewrite lin3d40_hp.rs_rep. exact R. }
 destruct (place_under ka b t X l r (btoks Bs) W (den Rr 0inf)
   K F J U (btoks_ge2 Bs B) eq_refl D) as (T & _ & P).
 split;[exact T|].
 unfold Walk. rewrite <-ls_app3.
 replace (N.to_nat a) with (S (S k)) by (unfold k;lia).
 unfold lin3w_wipe.CHr,W in P. rewrite lin3d40_hp.rs_rep in P. exact P.
Qed.
Theorem stripe_asc ka b t l s m g d z X z' Rt :
 6<=ka -> 2*(2+t)+5<=b+2<=12*ka -> lowerTrail ka (b+2) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 (s<=2*LpN (above ka))%N ->
 (Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) s)=d)%Z ->
 AscV (upperP ka) (Z.of_N (bigToken s m)) d z X z' ->
 let i:=b+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 ascent ka (two_in ka b l) (stripe ka b t) s m g (denZ (upperP ka) z Rt) -[tm]->+
 placed ka i (S t) l w (denZ (upperP ka) z' Rt).
Proof.
 intros K F J U T D H i w. rewrite upperSize in T,D.
 set (G:=N.of_nat (afterChild ka g)).
 destruct (H s m G T eq_refl ltac:(unfold G;lia) Rt [])
    as (Gs & R1 & Bs & s1 & m1 & Ge & BN & a & Rr & Z0 & (B & _ & P) & Q & R).
 rewrite !app_nil_r in Q.
 set (L:=ls (two_in ka b l) (btoks (stripe ka b t))).
 destruct (end_run L _ _ _ _ _ _ _ _ _ Q B) as (C & V & Y).
 destruct (walk_stripe ka b t X l _ _ _ _ K F J U V Y R) as (O & Run).
 split;[exact O|].
 specialize (P L (den R1 0inf)).
 unfold G in P. rewrite Nat2N.id,lin3d31_orbit.phiO_N in P.
 unfold ascent,denZ. rewrite Z0,trailRuns_den,upperSize.
 exact (evstep_progress_trans _ _ _ _ P (progress_trans _ _ _ _ C Run)).
Qed.

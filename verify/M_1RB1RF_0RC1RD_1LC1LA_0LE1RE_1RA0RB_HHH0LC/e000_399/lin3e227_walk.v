From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d40_hp lin3w_wipe.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3w_episodes.
Import ListNotations.
From L3 Require Import lin3e212_short lin3e36_resK lin3e115_entry lin3s3_ret lin3e20_asc lin3e9_inv lin3e221_blocks lin3e221_place lin3e223_place lin3e223_token lin3b2_rle lin3e9_ret lin3e227_place lin3e13_turn lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma hidden_walk ka nn b t X l r Bs a Rr :
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 token_floor ka (i4K ka b) t -> enables ka (i6K ka b) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 ge2 Bs -> (2<=a)%N ->
 gapsR Bs ([S0]^^(N.to_nat (a-2)) *> den Rr 0inf) = [S0]^^(N.to_nat (X-2)) *> r ->
 let i:=i6K ka b in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 exists c', Walk (ls (two_more ka b l) (btoks (blocks ka (i4K ka b) t))) Bs a Rr
     -[tm]->+ c' /\ pairState ka (b+2) (S t) (Placed w) l r c'.
Proof.
 intros K F J A E U B V R i w.
 set (k:=N.to_nat (a-2)).
 set (W:=repeat Tp (S k)).
 assert (D:rs (tl0 (lin3w_episodes.fw (btoks Bs) W)) (den Rr 0inf) =
   [S0]^^(N.to_nat (X-2)) *> r).
 { rewrite walk_blocks by (exact B || reflexivity).
   change (gapsR Bs (rs (repeat Tp k) (den Rr 0inf))=[S0]^^(N.to_nat (X-2)) *> r).
   rewrite lin3d40_hp.rs_rep. exact R. }
 destruct (place_hidden ka nn b t X l r (btoks Bs) W (den Rr 0inf)
   K F J A E U (btoks_ge2 Bs B) eq_refl D) as (T & c & P & H).
 split;[exact T|]. exists c. split;[|exact H].
 unfold Walk. rewrite <-ls_app3.
 replace (N.to_nat a) with (S (S k)) by (unfold k;lia).
 unfold lin3w_wipe.CHr,W in P. rewrite lin3d40_hp.rs_rep in P. exact P.
Qed.

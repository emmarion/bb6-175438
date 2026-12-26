From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e229_hit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m3_child lin3r13_psi lin3e19_cert.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e273_merge lin3e580_sound lin3e581_paid lin3e273_local lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition childReady (n:nat) (Y:Z) :=
 forall P rho g, n=S P -> (2<=P)%nat -> (rho<LpN n)%N -> (4<=g)%N ->
 psi (FE n tE) rho-Z.of_N g+(4*Z.of_nat n+8)=Y ->
 exists ct sf inc, childChk P rho g ct=Some ((2*P+3)%nat,sf,4%nat,inc,debc P) /\
 (sf<=2*LpN (2*P+3))%N.
Definition route P x g :=
 let n:=(2*S P+2)%nat in let y:=hitValue P x (Z.of_N g) in
 0<=y /\ 2*y<=5*4^Z.of_nat n /\ childReady n y.
Lemma accepted_route P x g :
 let y:=hitValue P x (Z.of_N g) in
 (0<=y /\ 4*y<=p4 (2*S P+2)) -> accepts P y -> route P x g.
Proof.
 intros y [L U] (a & j & t & W). rewrite p4_eq in U.
 assert (H:2*y<=5*4^Z.of_nat (2*S P+2)) by lia.
 split;[exact L|]. split;[exact H|]. intros q rho b E A B C D.
 exact (all_sound q _ rho b y a j t E A B C D L H W).
Qed.
Lemma old_route d x g : lin3e273_local.landing d x g -> route (dP d) x g.
Proof.
 intros (L & H & W). split;[exact L|]. split;[exact H|].
 intros q rho b E A B C D.
 exact (gate_sound q _ rho b _ (dkc d) (djc d) (dkk d) E A B C D L H W).
Qed.

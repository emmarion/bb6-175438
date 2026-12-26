From BusyCoq Require BB62 Helper TM.
From L3 Require lin3m2_ahalf lin3w_episodes lin3w_wipe.
From L3 Require Import lin3e12_place lin3e35_wok lin3e26_step.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e35_size lin3e37_lean.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_train lin3d27_death lin3e13_turn lin3e19_cert lin3e35_kap lin3e35_cst lin3e36_deb.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_hcr lin3e36_res lin3e21_res lin3e9_unit lin3c3_marker lin3b1_jump lin3e19_cycle lin3e16_turn lin3e89_climb.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section EndPair.
Variable ka : nat.
Hypothesis K : (3<=ka)%nat.
Notation P0 := (P0K ka).
Notation P := (PK ka).
Notation kc := (lin3e36_res.kcK ka).
Notation c1 := (c1Z P0 (dK ka) kc).
Notation kp := (kpZ P0 kc).
Definition plain_return l (X:N) (g:nat) Z :=
 ls l [2%nat;N.to_nat X] {{C}}>
 [S1] *> [S0]^^(6*Lp P+2) *> trainR (dtr P) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> Z).
Theorem direct_place k0 j Wa rhoa na Wb rhob nb l xm x0 X0 Ktop r0 Z g :
 ResOK P0 c1 kp kc k0 j xm x0 [(Wa,rhoa,na,Wb,rhob,nb)] ->
 (2<=X0)%N -> 30*(Z.of_N X0-6)=L30 P0 c1 kp kc x0 ->
 R30 P0 c1 kp kc (debc P0) x0=30*(UKKv ka+Z.of_nat g) ->
 Forall (le 2) Ktop ->
 rs (tl0 (lin3w_episodes.fw Ktop [Tp])) r0=[S0]^^(N.to_nat (X0-2)) *> Z ->
 exists X, (2<=X)%N /\ 30*(Z.of_N X-6)=L30 P0 c1 kp kc (Z.of_nat rhoa) /\
 lin3w_wipe.CHr (resL (resL l nb Wb) na Wa) Ktop [Tp] r0 -[tm]->+ plain_return l X g Z.
Proof.
 intros (Ca & Cb & Erb & Era & _ & A & B & Win & _) HX EL G F R.
 destruct (e19_cert P0 (hK ka) (clK ka) c1 kp kc (hl_K ka K) (crK ka)
   (res_K ka K) ltac:(pose proof (P0_ge ka K);lia) (debB_K ka K)
   k0 j _ _ _ _ _ _ Ca Cb Erb A B Win) as (ct & s & n & Ch & S1).
 destruct (arrival30 P0 c1 kp kc (debc P0) _ _ _ _ _ _ _ _ _ _ Ca Cb Erb Ch S1)
   as (_ & O & L).
 destruct Ca as (Wa0 & H & _ & E). destruct Cb as (Wb0 & _).
 set (d:=Z.of_N X0-2-4-Z.of_nat (usedF (FE (S P0) tE) rhoa rhoa)-
   Z.of_nat (lin3m2_ahalf.cOv (S P0))-Z.of_nat (debc P0)-U16 P0).
 pose proof (r0_30 P0 c1 kp kc (debc P0) x0 rhoa s (Z.of_N X0) d Era H E EL O S1 eq_refl) as D.
 change (30*(d-Z.of_N (bOf (S P) s))=R30 P0 c1 kp kc (debc P0) x0) in D. rewrite G in D.
 assert (U:UKKv ka=8*Z.of_N (LpN P)-3*Z.of_nat P-4) by exact (UK_K ka K).
 assert (Pos:0<=d) by (clear -D U;pose proof (LpN_lin P);unfold PK in *;lia).
 pose proof (placeB_K ka s (Z.to_N d) g K S1 ltac:(lia)) as Pl.
 set (g2:=Z.to_nat (d+U16 P0)).
 assert (Y:0<=U16 P0) by exact (hu_K ka K).
 rewrite <- (Nat2N.id rhob) in Wb0.
 destruct (e16_turn P0 Wa rhoa na Wb (N.of_nat rhob) (N.of_nat (3*rhoa+na+2)) nb ct
    (S P) s 4 n (debc P0) l [] Ktop [Tp] r0 g2 (N.to_nat (Z.to_N d)) Z F eq_refl Wa0 Wb0 H
    (Nat2N.id _) Ch S1) as (_ & _ & _ & Go).
 - change (U16 P0<=Z.of_nat g2). unfold g2. lia.
 - change (Z.of_nat (N.to_nat (Z.to_N d))=Z.of_nat g2-U16 P0). unfold g2. lia.
 - rewrite R. f_equal. f_equal. unfold g2,d in *. lia.
 - set (nn:=(n+3+N.of_nat nb)%N).
   pose proof (e12_placeB P s nn _ _ l Z ltac:(unfold PK;lia) Pl) as Step.
   replace (N.to_nat nn) with (N.to_nat n+(3+nb))%nat in Step by (unfold nn;lia).
   rewrite Nat2N.id in Step. exists (6+3*s+nn)%N.
   split;[lia|]. split;[unfold nn;lia|]. unfold plain_return.
   replace (N.to_nat (6+3*s+nn)) with (6+3*N.to_nat s+(N.to_nat n+(3+nb)))%nat by (unfold nn;lia).
   exact (progress_trans _ _ _ _ Go Step).
Qed.
End EndPair.

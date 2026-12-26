From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_episodes lin3w_wipe.
From L3 Require Import lin3e12_place.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_lang lin3k_phi lin3d25_train lin3d27_death lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e72_ind lin3e9_inv lin3c3_marker lin3e96_ind lin3e50_sweep lin3e137_emp lin3e13_turn lin3e452_exit.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition last_side ka g Z :=
 [S1]^^6 *> [S0]^^(6*Lp (PK ka)) *>
 trainR (dtr (PK ka)) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> Z).
Lemma plain_spec m Fb X g Z st cs :
 let ka:=(S m+2)%nat in
 specL m Fb=Some (st,cs) -> (2<=X)%N -> (cs<=X-2)%N ->
 plain_return ka (Lres m Fb) X g Z -[tm]->*
 lin3e50_sweep.rden st (LbotL m Fb)
   ([S0]^^(N.to_nat (X-2-cs)) *> last_side ka g Z).
Proof.
 intros ka ES H C.
 set (r0:=[S0]^^(6*Lp (PK ka)) *>
   trainR (dtr (PK ka)) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> Z)).
 assert (A:Forall (fun Y=>(2<=Y)%N) [X]) by (constructor;[exact H|constructor]).
 pose proof (e13_trail [] X [] [Tp] r0 (Forall_nil _) eq_refl A) as B.
 change (rs (tl0 (lin3w_episodes.fw (btoks [X]) [Tp])) r0=
    [S0]^^(N.to_nat (X-2)) *> last_side ka g Z) in B.
 replace (N.to_nat (X-2)) with (N.to_nat cs+N.to_nat (X-2-cs))%nat in B by lia.
 rewrite zeros_split in B.
 assert (F:Forall (le 2) (btoks [X])) by (apply btoks_ge2;exact A).
 replace (plain_return ka (Lres m Fb) X g Z) with
   (lin3w_wipe.CHr (Lres m Fb) (btoks [X]) [Tp] r0).
 2:{ unfold plain_return,lin3w_wipe.CHr,r0. cbn [rs rc].
     replace (6*Lp (PK ka)+2)%nat with (S (S (6*Lp (PK ka)))) by lia. reflexivity. }
 unfold Lres,specL,LbotL in *. destruct (Nat.even m).
 - exact (end2_odd (S m) (seqL m) Fb st cs _ [Tp] r0 _ ES F eq_refl B).
 - exact (end2_even (seqL m) (FbStop m Fb) st cs _ [Tp] r0 _ ES F eq_refl B).
Qed.

From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e12_unit2.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
From L3 Require Import lin3e12_inv2 lin3e38_win lin3e503_land.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma ok_complete w : okW w -> exists l s, okS w=Some (l,s).
Proof.
 induction w as [|x w IH].
 - intro. eexists. eexists. reflexivity.
 - intros (H & V). destruct (IH H) as (l & s & E).
   pose proof (okS_ok _ _ _ E) as (_ & B & C).
   cbn [okS]. rewrite E. destruct x;try (eexists; eexists;reflexivity);
     try (subst w;eexists;eexists;reflexivity).
   rewrite (proj2 (N.leb_le 1 s) ltac:(lia)). eexists. eexists. reflexivity.
Qed.
Theorem land_iff P r : (3<=P)%nat -> (LandP2 P r <-> full_land P r).
Proof.
 intro H. split;[|exact (full_land_sound _ _ H)].
 intros (A & B & C & D & E & u & W & I & O).
 apply (proj1 (land_exact _ _ H)). unfold LandB2. cbv zeta.
 rewrite !andb_true_iff,!N.eqb_eq,N.leb_le,!Z.leb_le,W,tail3_wNF.
 destruct (ok_complete _ I) as (l & s & F). destruct (ok_complete _ O) as (m & v & J).
 rewrite F,J. assert (T:((Y1 P r+4) mod 4=0)%Z) by lia.
 rewrite <-(Z2N.id _ C) in T. change (Z.of_N (Z.to_N (Y1 P r+4)) mod Z.of_N 4=0)%Z in T.
 rewrite <-N2Z.inj_mod in T. repeat split;try reflexivity;lia.
Qed.

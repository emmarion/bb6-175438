From BusyCoq Require BB62 Helper.
From L3 Require lin3d27_death lin3e12_place.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3c3_marker lin3e51_wakef.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e107_cfold lin3e138_life1.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fz1L (p x : nat) : list sym := fzBL p 0 ++ [S1] ++ [S0]^^x.
Lemma fz1_L p x r : fzB p ([S1] *> [S0]^^x *> r) = fz1L p x *> r.
Proof. unfold fz1L. rewrite !Str_app_assoc. exact (fzB_L p 0 ([S1] *> [S0]^^x *> r)). Qed.
Definition fb1L (p g : nat) : list sym := trainL (lin3e12_place.dtr p) ++ mk6 ++ [S0]^^6 ++ lin3d27_death.Ddeath ++ [S0]^^g.
Lemma fb1_L p g r : fbehind1 p g r = fb1L p g *> r.
Proof. unfold fbehind1, fb1L. rewrite trainR_L, !Str_app_assoc. reflexivity. Qed.

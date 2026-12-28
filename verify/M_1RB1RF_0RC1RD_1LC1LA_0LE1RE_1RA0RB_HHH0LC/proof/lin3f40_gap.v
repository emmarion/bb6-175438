From L3 Require Import e112_to_e216_room e121_to_e202_path e15_to_e17_bval e17_to_e54_endl e201_to_e203_parent e56_to_e84_odd e74_to_e91_irr
 e74_to_e96_ind.
From BusyCoq Require BB62 Helper.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import lin3e17_val.
From Coq Require Import List Arith NArith ZArith Bool.
Import lin3e72_ind lin3e84_seq lin3e96_ind lin3e112_cls lin3e112_join lin3e91_irr lin3e121_ind lin3e51_wakef.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition DeathGap (m:nat) (Fb1:N) (g:nat) (rr:side) (dst:Q*tape) : Prop :=
 exists gd:nat,
 Z.of_nat gd=gDeath (S (S m)) (seqL (S m)) (Fb0of m (aEBN m Fb1)) (dtsN (S (qE m))) /\
 dst=DthAt (S m) (Z.to_N (Fb1I (S (S m)) (seqL (S m)) (Fb0of m (aEBN m Fb1)) (dtsN (S (qE m))))) true gd
   (lin3e51_wakef.fzB (PbS m (S (qE m))) ([S1] *> [S0]^^g *> rr)).
Lemma next_front m : PbS m (S (qE m))=lin3e201_law.front (lin3e201_apply.t0 m).
Proof. unfold lin3e201_law.front,lin3e201_apply.t0. rewrite !lin3e84_seq.lp_S. lia. Qed.

From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e39_link lin3e257_budget.
Import ListNotations.
From L3 Require Import lin3e40_lvg lin3e257_gate lin3e34_tr lin3e288_class lin3e27_geo lin3e27_inv.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma incoming_nonnegative d e s u :
 LvD e -> betweenD d e s u -> 0<=u.
Proof.
 intros (_ & _ & _ & L & _) (rs & G & _ & _ & (_ & _ & _ & U & _) & _).
 exact (Z.le_trans _ _ _ L U).
Qed.
Lemma last_monotone l k a :
 2<=l -> 0<=vL l k a -> rbG l k a<=rdG l k a.
Proof.
 intros L H. apply (vL_mono _ L k).
 unfold rbG,rdG,rcG. rewrite !vL_reG,vL_scG,vL_reG.
 assert (M:1<=muL l) by (unfold muL;lia).
 set (w:=vL l k a) in *. set (m:=muL l) in *.
 assert (P:0<=m*w) by nia.
 apply Z.mul_le_mono_nonneg_l;[lia|].
 assert (J:m*w<=l*(m*w)) by nia. nia.
Qed.
Lemma last_valid d rs r :
 LvD d -> TrGL (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) rs ->
 Firstd d r rs -> roomR d r (length rs) ->
 valid_exit d (last (newL (dP d) r rs) 0).
Proof.
 intros D H F C.
 destruct (crossG_core _ _ _ _ _ _ _ _ _ _ _ D rs r 4096%N H F C (N.le_refl _))
   as (_ & _ & _ & _ & _ & U & B & _).
 split;[exact U|]. pose proof (proj1 (proj2 (proj2 (proj2 D)))). lia.
Qed.

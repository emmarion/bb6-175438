From BusyCoq Require Helper TM.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3c3_marker lin3e190_merge lin3e194_cut lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train lin3e394_cross lin3e394_odd lin3e401_scale lin3e96_ind lin3e403_word lin3e246_phase lin3e359_return lin3e203_ret lin3e403_walk lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma stop_room F s g n :
 famOK F -> (s<=maxSN F)%N ->
 let U:=offset F s g in
 cellsFN F (stopAt F U)+remGap F U<=mass F s n g.
Proof.
 intros K S0a U.
 assert (A:(U<=psi F s)%Z) by (unfold U,offset;lia).
 pose proof (stop_spec F U (Z.le_trans _ _ _ A (increasing _ _ _ K (N.le_refl _) S0a))) as Cut.
 pose proof (cutoff_le _ _ _ _ s K Cut A) as J.
 destruct Cut as (_ & E & _). unfold U in E,J |- *. unfold offset,psi in E,J |- *. unfold mass. lia.
Qed.
Theorem odd_exit q e p b c l s m G :
 scales3 q (e-2) -> far_scale (sizeD q (e-2)) p ->
 (power e<=Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 (s<=2*LpN q)%N ->
 stoppedOdd q (mk6 *> trainE e b (farS (FarO (S (S p))))) c l s m G ->
 exists dst, c -[tm]->+ dst /\
 paid_out q e p (atOdd q s G) b (mass (FO q t1) s (N.to_nat m) (N.to_nat G)) l dst.
Proof.
 intros Scale Size (Paid & Top) L (H & M & ->).
 destruct (odd_word_size q _ _ _ _ ltac:(destruct Scale;lia) H M) as (W & RepW & Width & Eq).
 pose proof (cross_only q (e-2) _ _ _ b Scale M RepW (enough_cross q e b Scale Paid)) as Path.
 unfold trainE. replace (e-1) with (S (e-2)) by (destruct Scale;lia).
 rewrite Eq.
 match goal with |- context [cfgS _ _ ?left ?j _] =>
   destruct (Path left j (farS (FarO (S (S p))))) as (mid & Run & D) end.
 rewrite Nat2N.id in Run,D.
 pose proof (stop_room (FO q t1) s (N.to_nat G) (N.to_nat m) (or_intror eq_refl) L) as Bound.
 rewrite <-Width in D.
 match type of D with before_drop _ _ _ ?j _ _ _ _ =>
 replace j with (mass (FO q t1) s (N.to_nat m) (N.to_nat G)) in D by (clear - Bound;lia) end.
 destruct (costed q e p _ b _ _ mid Scale Size Top M D) as (dst & Move & Out).
 exists dst. exact (conj (evstep_progress_trans _ _ _ _ Run Move) Out).
Qed.
